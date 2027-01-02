//! Static accounting by source location. Group only identical copies after
//! the semantic checker has charged the call tree and counted backedges.
use crate::Diagnostic;
use crate::lexer::Token;
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub const DEPTH: usize = 32;
pub const STEPS: u64 = 16_777_216;

pub fn limit(compute: bool) -> u64 {
    if compute { 1_048_576 } else { 65_536 }
}

struct Entry<'s> {
    at: Token<'s>,
    factors: Vec<u32>,
    unit_calls: u64,
    unit_steps: u64,
}

#[derive(Default)]
pub struct Ledger<'s>(Vec<Entry<'s>>);

struct Site {
    line: usize,
    column: usize,
    callee: Option<String>,
    copies: u64,
    factors: Vec<u32>,
    unit_calls: u64,
    unit_steps: u64,
}

pub struct Report {
    name: String,
    compute: bool,
    depth: usize,
    calls: u64,
    steps: u64,
    sites: Vec<Site>,
}

impl Site {
    fn repetitions(&self) -> u64 {
        self.factors.iter().fold(self.copies, |n, &factor| {
            n.saturating_mul(u64::from(factor))
        })
    }

    fn calls(&self) -> u64 {
        self.repetitions().saturating_mul(self.unit_calls)
    }
    fn steps(&self) -> u64 {
        self.repetitions().saturating_mul(self.unit_steps)
    }
}

impl<'s> Ledger<'s> {
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn truncate(&mut self, n: usize) {
        self.0.truncate(n);
    }

    pub fn call(&mut self, at: Token<'s>, calls: usize, steps: u64) {
        self.0.push(Entry {
            at,
            factors: Vec::new(),
            unit_calls: 1 + calls as u64,
            unit_steps: steps,
        });
    }

    pub fn open(&mut self, at: Token<'s>) -> usize {
        let start = self.len();
        self.0.push(Entry {
            at,
            factors: Vec::new(),
            unit_calls: 0,
            unit_steps: 1,
        });
        start
    }

    pub fn close(&mut self, start: usize, bound: u32) {
        for site in &mut self.0[start..] {
            site.factors.insert(0, bound);
        }
    }

    fn grouped(&self) -> Vec<Site> {
        let mut rows = BTreeMap::new();
        for entry in &self.0 {
            let at = entry.at;
            let callee = (entry.unit_calls != 0).then_some(at.text);
            let key = (
                at.line,
                at.column,
                callee,
                &entry.factors,
                entry.unit_calls,
                entry.unit_steps,
            );
            *rows.entry(key).or_insert(0u64) += 1;
        }
        rows.into_iter()
            .map(
                |((line, column, callee, factors, unit_calls, unit_steps), copies)| Site {
                    line,
                    column,
                    callee: callee.map(str::to_owned),
                    copies,
                    factors: factors.clone(),
                    unit_calls,
                    unit_steps,
                },
            )
            .collect()
    }

    pub fn report(
        &self,
        name: &str,
        compute: bool,
        depth: usize,
        calls: usize,
        steps: u64,
    ) -> Report {
        let sites = self.grouped();
        debug_assert_eq!(sites.iter().map(Site::calls).sum::<u64>(), calls as u64);
        debug_assert_eq!(sites.iter().map(Site::steps).sum::<u64>(), steps);
        Report {
            name: name.to_string(),
            compute,
            depth,
            calls: calls as u64,
            steps,
            sites,
        }
    }

    pub fn exceeded(
        &self,
        at: Token<'_>,
        compute: bool,
        depth: usize,
        calls: u64,
        earlier: &[Report],
    ) -> Box<Diagnostic> {
        let cap = limit(compute);
        let mut error = at.error(
            "E79",
            format!("call tree needs {calls} calls (limit {cap}) at depth {depth} (limit {DEPTH})"),
        );
        let local = self.grouped();
        let mut sites = &local;
        let mut factors = Vec::new();
        let mut scale = 1u64;
        // Descendants are included in their parent. These notes are one path,
        // not independent charges to be added to the total.
        for _ in 0..=DEPTH {
            let Some(site) = sites.iter().rev().max_by_key(|s| s.calls()) else {
                break;
            };
            let Some(callee) = &site.callee else { break };
            if site.calls() == 0 {
                break;
            }
            if site.copies != 1 {
                factors.push(site.copies.to_string());
            }
            factors.extend(site.factors.iter().map(u32::to_string));
            scale = scale.saturating_mul(site.repetitions());
            let prefix = if factors.is_empty() {
                "1".into()
            } else {
                factors.join(" * ")
            };
            let total = scale.saturating_mul(site.unit_calls);
            error = error.note(
                Token {
                    text: callee,
                    line: site.line,
                    column: site.column,
                },
                format!(
                    "{callee} contributes {prefix} * (1 + {}) = {total} calls",
                    site.unit_calls - 1
                ),
            );
            let Some(child) = earlier.iter().find(|r| r.name == *callee) else {
                break;
            };
            sites = &child.sites;
        }
        error
    }
}

impl Report {
    pub fn rename(&mut self, names: &BTreeMap<String, String>) {
        for name in std::iter::once(&mut self.name)
            .chain(self.sites.iter_mut().filter_map(|s| s.callee.as_mut()))
        {
            if let Some(full) = names.get(name) {
                name.clone_from(full);
            }
        }
    }

    fn write(&self, out: &mut String) {
        // All names are checked AID identifiers or qualified identifiers.
        let profile = if self.compute { "compute" } else { "default" };
        let cap = limit(self.compute);
        write!(out,r#"{{"procedure":"{}","profile":"{profile}","depth":{},"calls":{},"steps":{},"limits":{{"depth":{DEPTH},"calls":{cap},"walk":{cap},"steps":{STEPS}}},"sites":["#,self.name,self.depth,self.calls,self.steps).unwrap();
        for (i, s) in self.sites.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let callee = s
                .callee
                .as_ref()
                .map_or_else(|| "null".to_owned(), |name| format!(r#""{name}""#));
            write!(out,r#"{{"line":{},"column":{},"callee":{callee},"copies":{},"factors":{:?},"unit_calls":{},"unit_steps":{},"calls":{},"steps":{}}}"#,
                   s.line,s.column,s.copies,s.factors,s.unit_calls,s.unit_steps,s.calls(),s.steps()).unwrap();
        }
        out.push_str("]}");
    }
}

pub fn json(costs: &[Report], selected: Option<&str>) -> Result<String, String> {
    let mut out = String::from("[");
    for row in costs
        .iter()
        .filter(|r| selected.is_none_or(|name| name == r.name))
    {
        if out.len() > 1 {
            out.push_str(",\n");
        }
        row.write(&mut out);
    }
    if out.len() == 1 {
        return Err("no matching procedure".into());
    }
    out.push_str("]\n");
    Ok(out)
}
