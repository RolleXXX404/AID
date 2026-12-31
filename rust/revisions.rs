//! Exact, transactional proof reuse between complete source revisions.
//! The table accepts only successes from the verifier in this process.
//! No serialized evidence or user-supplied cache keys are accepted.

use crate::{
    CodegenOptions, Laws, Module, Target, compile_request, diagnostic::quoted, post::Snapshot,
};
use std::collections::VecDeque;
use std::ffi::OsString;
use std::process::Command;
use std::sync::Arc;

const ENTRY_LIMIT: usize = 64;

/// Native solver identity at a request boundary. In the absence of an
/// identifiable native Z3, the ordinary fallback remains available but
/// the revision cannot rely on, or populate, the previous proof table.
#[derive(PartialEq, Eq)]
struct Engine {
    version: Vec<u8>,
    path: OsString,
}

fn engine() -> Option<Engine> {
    let path = std::env::var_os("PATH")?;
    let output = Command::new("z3").arg("-version").output().ok()?;
    (output.status.success()
        && output.stderr.is_empty()
        && output.stdout.starts_with(b"Z3 version "))
    .then_some(Engine {
        version: output.stdout,
        path,
    })
}

struct Entry {
    name: String,
    query: String,
    names: Vec<String>,
    leading: usize,
    count: usize,
    requirements: usize,
    calls: usize,
    invariants: usize,
    bytes: usize,
}

#[derive(Clone, Default)]
pub(crate) struct Cache {
    entries: VecDeque<Arc<Entry>>,
    bytes: usize,
    limit: usize,
    reused: Vec<bool>,
}

impl Cache {
    pub(crate) fn lookup(&mut self, proof: &Snapshot, names: &[String], leading: usize) -> bool {
        let Some(i) = self.entries.iter().position(|k| {
            k.name == proof.name
                && k.count == proof.count
                && k.leading == leading
                && k.requirements == proof.entry_requirements
                && k.calls == proof.call_checks
                && k.invariants == proof.invariant_checks
                && k.query == proof.query
                && k.names == names
        }) else {
            return false;
        };
        let item = self.entries.remove(i).expect("position in proof table");
        self.entries.push_back(item);
        self.reused.push(true);
        true
    }

    pub(crate) fn admit(&mut self, proof: &Snapshot, names: &[String], leading: usize) {
        self.reused.push(false);
        let bytes =
            proof.query.len() + proof.name.len() + names.iter().map(String::len).sum::<usize>();
        if bytes > self.limit {
            return;
        }
        while self.entries.len() >= ENTRY_LIMIT || self.bytes > self.limit - bytes {
            self.bytes -= self
                .entries
                .pop_front()
                .expect("nonempty proof table")
                .bytes;
        }
        self.bytes += bytes;
        self.entries.push_back(Arc::new(Entry {
            name: proof.name.clone(),
            query: proof.query.clone(),
            names: names.to_vec(),
            leading,
            count: proof.count,
            requirements: proof.entry_requirements,
            calls: proof.call_checks,
            invariants: proof.invariant_checks,
            bytes,
        }));
    }
}

/// A new session always starts empty. Options cannot change within the session.
pub struct ProofSession {
    target: Target,
    group_size: usize,
    required: Vec<String>,
    capacity: usize,
    engine: Option<Engine>,
    cache: Cache,
}

/// Physical query counts include the entry feasibility check, where present.
#[derive(Debug)]
pub struct Procedure {
    pub name: String,
    pub conditions: usize,
    pub queries: usize,
    pub smt_bytes: usize,
    pub reused: bool,
}

#[derive(Debug)]
pub struct Report {
    pub procedures: Vec<Procedure>,
    pub solver_queries: usize,
    pub reused_queries: usize,
    pub group_size: usize,
    pub target: Target,
    pub sumsq: Vec<String>,
}

impl Report {
    /// One completed request, using the same JSON schema as the Python CLI.
    pub fn json(&self, request: usize) -> String {
        let target = match self.target {
            Target::Aarch64 => "aarch64",
            Target::Riscv64 => "riscv64",
            Target::X86_64 => "x86_64",
            Target::Wasm32 => "wasm32",
        };
        let rows = self
            .procedures
            .iter()
            .map(|p| {
                format!(
                    r#"{{"procedure":{},"conditions":{},"queries":{},"smt_bytes":{},"passes":1,"reused_queries":{},"reused":{}}}"#,
                    quoted(&p.name),
                    p.conditions,
                    p.queries,
                    p.smt_bytes,
                    if p.reused{p.queries}else{0},
                    p.reused
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let sums = self
            .sumsq
            .iter()
            .map(|s| quoted(s))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"format":"aid.incremental","version":1,"request":{request},"ok":true,"target":"{target}","group_size":{},"procedures":[{rows}],"sumsq":[{sums}],"solver_queries":{},"reused_queries":{}}}"#,
            self.group_size, self.solver_queries, self.reused_queries
        )
    }
}

impl ProofSession {
    pub fn new(
        target: Target,
        group_size: usize,
        capacity: usize,
        required: Vec<String>,
    ) -> Result<Self, &'static str> {
        if !(1..=8).contains(&group_size) {
            return Err("claim groups must contain 1..8 conditions");
        }
        if required.iter().any(String::is_empty) {
            return Err("empty reduction name");
        }
        Ok(Self {
            target,
            group_size,
            capacity,
            required,
            engine: None,
            cache: Cache::default(),
        })
    }

    pub fn clear(&mut self) {
        self.engine = None;
        self.cache = Cache::default();
    }

    /// Retain the old table if any part of the compilation fails, including
    /// checking a requested law after all ordinary solver obligations.
    pub fn verify<'s>(&mut self, source: &'s str) -> crate::Result<(Module<'s>, Report)> {
        let identity = if self.capacity == 0 { None } else { engine() };
        if self.engine != identity {
            self.clear();
            self.engine = identity;
        }
        let mut next = self.cache.clone();
        next.limit = if self.engine.is_some() {
            self.capacity
        } else {
            0
        };
        let module = compile_request(
            source,
            self.target,
            false,
            CodegenOptions::default(),
            &Default::default(),
            Laws {
                group_size: self.group_size,
                required: &self.required,
                names: None,
                cache: Some(&mut next),
            },
        )
        .map_err(|mut errors| Box::new(errors.pop().expect("nonempty diagnostics")))?;
        assert_eq!(module.proofs.len(), next.reused.len());
        let procedures = module
            .proofs
            .iter()
            .zip(std::mem::take(&mut next.reused))
            .map(|(p, reused)| Procedure {
                name: p.name.clone(),
                conditions: p.count,
                queries: p.solver_queries(),
                smt_bytes: p.query.len(),
                reused,
            })
            .collect::<Vec<_>>();
        let count = |hit| {
            procedures
                .iter()
                .filter(|p| p.reused == hit)
                .map(|p| p.queries)
                .sum()
        };
        let report = Report {
            solver_queries: count(false),
            reused_queries: count(true),
            group_size: self.group_size,
            target: self.target,
            sumsq: self.required.clone(),
            procedures,
        };
        self.cache = next;
        Ok((module, report))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile;

    const SIMPLE: &str = "proc keep(n:u32)->u32 uses[] ensures[result==n]{return n;}";
    const BRANCH: &str = concat!(
        "fn bound(x:u32)->u32 requires[x<4] ensures[result<=3]=x;",
        "proc pick(y:u32)->u32 uses[] ensures[result<=3]{guard y<4 else return 0;return bound(y);}",
        "proc stable(n:u64)->u64 uses[] ensures[result==n]{return n;}"
    );

    #[test]
    fn recheck_changes_and_never_admit_incomplete_or_failed_revisions() {
        let mut session = ProofSession::new(Target::Aarch64, 8, 1 << 20, Vec::new()).unwrap();
        let body = BRANCH.replace("=x;", "=3;");
        let law = body.replacen("result<=3]", "result==3]", 1);
        for (src, want) in [(BRANCH, 5), (BRANCH, 0), (&body, 2), (&law, 4)] {
            let (module, report) = session.verify(src).unwrap();
            let fresh = compile(src, Target::Aarch64).unwrap();
            assert_eq!(module.llvm_ir(), fresh.llvm_ir());
            assert_eq!(report.solver_queries + report.reused_queries, 5);
            if session.engine.is_some() {
                assert_eq!(report.solver_queries, want);
            } else {
                assert_eq!(report.reused_queries, 0);
            }
        }
        let old = session.cache.entries.len();
        for (broken, code) in [
            (format!("{SIMPLE}{}", BRANCH.replace("=x;", "=7;")), "E72"),
            (BRANCH.replace("x<4", "x<0"), "E75"),
            (BRANCH.replace("y<4", "y<=4"), "E76"),
            (BRANCH.replace("return n;", "return n+1;"), "E16"),
        ] {
            let error = session.verify(&broken).err().unwrap();
            assert_eq!(error.code, code);
            assert_eq!(session.cache.entries.len(), old);
        }
        assert_eq!(session.verify(SIMPLE).unwrap().1.solver_queries, 1);
        session.clear();
        assert_eq!(session.verify(SIMPLE).unwrap().1.solver_queries, 1);
        for cap in [0, 1] {
            let mut s = ProofSession::new(Target::Aarch64, 1, cap, Vec::new()).unwrap();
            for _ in 0..2 {
                assert_eq!(s.verify(SIMPLE).unwrap().1.solver_queries, 1);
                assert!(s.cache.entries.is_empty());
            }
        }
        assert!(ProofSession::new(Target::Aarch64, 9, 0, Vec::new()).is_err());
    }

    #[test]
    fn never_reuse_after_reordering_acquires_or_changing_a_claim() {
        let source = "proc watch(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)]
            ensures[reads(a)==1,before(a,0,b,0)]{let x=acquire(a);let y=acquire(b);return x^y;}";
        let mut s = ProofSession::new(Target::Aarch64, 8, 1 << 20, Vec::new()).unwrap();
        s.verify(source).unwrap();
        for bad in [
            source.replace(
                "let x=acquire(a);let y=acquire(b);",
                "let y=acquire(b);let x=acquire(a);",
            ),
            source.replace("before(a,0,b,0)", "before(b,0,a,0)"),
        ] {
            let diagnostic = s.verify(&bad).err().unwrap();
            assert_eq!(diagnostic.code, "E72");
            assert_eq!(diagnostic.counterexample.unwrap().condition, 2);
        }
        let (_, row) = s.verify(source).unwrap();
        if s.engine.is_some() {
            assert_eq!(row.reused_queries, 1);
        }
    }

    #[test]
    fn requested_recurrence_checked_on_every_revision() {
        let mut s = ProofSession::new(Target::Aarch64, 1, 1 << 20, vec!["power".into()]).unwrap();
        let code = include_str!("../examples/arithmetic/sumsq.aid");
        for _ in 0..2 {
            let (m, r) = s.verify(code).unwrap();
            assert!(m.sumsq("power").is_some());
            assert_eq!(r.sumsq, ["power"]);
            assert_eq!(
                s.verify(&code.replace("samples[k]", "samples[0]"))
                    .err()
                    .unwrap()
                    .code,
                "E73"
            );
        }
    }

    #[test]
    fn cache_bounds_and_all_comparison_components() {
        let mut store = Cache {
            limit: 65536,
            ..Cache::default()
        };
        let mut row = Snapshot {
            name: "f".into(),
            query: "query".into(),
            count: 3,
            entry_requirements: 1,
            call_checks: 0,
            invariant_checks: 2,
        };
        let words = ["p0".to_owned()];
        store.admit(&row, &words, 2);
        assert!(store.lookup(&row, &words, 2));
        assert!(!store.lookup(&row, &["p1".to_owned()], 2));
        assert!(!store.lookup(&row, &words, 1));
        row.entry_requirements = 0;
        assert!(!store.lookup(&row, &words, 2));
        row.entry_requirements = 1;
        row.call_checks = 1;
        assert!(!store.lookup(&row, &words, 2));
        row.call_checks = 0;
        row.invariant_checks = 1;
        assert!(!store.lookup(&row, &words, 2));
        row.invariant_checks = 2;
        row.count = 4;
        assert!(!store.lookup(&row, &words, 2));
        row.count = 3;
        row.query = "other".into();
        assert!(!store.lookup(&row, &words, 2));
        row.query = "query".into();
        for i in 1..ENTRY_LIMIT {
            row.name = format!("p{i}");
            assert!(!store.lookup(&row, &words, 2));
            store.admit(&row, &words, 2);
        }
        row.name = "f".into();
        assert!(store.lookup(&row, &words, 2));
        row.name = "extra".into();
        store.admit(&row, &words, 2);
        row.name = "p1".into();
        assert!(!store.lookup(&row, &words, 2));
        assert_eq!(store.entries.len(), ENTRY_LIMIT);
        assert_eq!(
            store.bytes,
            store.entries.iter().map(|e| e.bytes).sum::<usize>()
        );
    }
}
