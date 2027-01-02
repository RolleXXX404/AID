//! Safe, dependency-free experimental front end for AID Language.
mod ast;
mod casts;
mod check;
mod cost;
mod diagnostic;
pub mod guide;
mod lexer;
mod llvm;
mod namespaces;
mod numeric;
mod ownership;
mod parser;
mod post;
mod real;
pub mod revisions;
mod solver;
mod sumsq;

#[cfg(feature = "research-prefix")]
pub use post::prefix_experiment;

#[cfg(feature = "research-matrix")]
#[path = "../verification/research/matrix/spec.rs"]
pub mod matrix_experiment;

pub use diagnostic::{CallFailure, Counterexample, Diagnostic, InconclusiveProof, Note, explain};
pub use llvm::LoopPolicy;
pub use post::Snapshot as ProofSnapshot;
use std::str::FromStr;
pub use sumsq::SumSquares;

const MAX_DEPTH: usize = 128;
// Keep recursive parser and checker frames small even with rich diagnostics.
pub type Result<T> = std::result::Result<T, Box<Diagnostic>>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    Aarch64,
    Riscv64,
    X86_64,
    Wasm32,
}

impl FromStr for Target {
    type Err = &'static str;

    fn from_str(name: &str) -> std::result::Result<Self, Self::Err> {
        match name {
            "aarch64" => Ok(Self::Aarch64),
            "riscv64" => Ok(Self::Riscv64),
            "x86_64" => Ok(Self::X86_64),
            "wasm32" => Ok(Self::Wasm32),
            _ => Err("expected aarch64, riscv64, x86_64 or wasm32"),
        }
    }
}

/// A complete, independently checked program. When names were linked from
/// multiple scopes we keep owned output, without leaking an identifier arena.
pub struct Module<'s> {
    body: Body<'s>,
    symbols: Vec<String>,
    proofs: Vec<post::Snapshot>,
    costs: Vec<cost::Report>,
    squares: std::collections::BTreeMap<String, SumSquares>,
}

struct Core<'s> {
    program: ast::Program<'s>,
    widths: numeric::Widths,
    target: Target,
    options: CodegenOptions,
}

#[derive(Clone, Default, Debug)]
pub struct CodegenOptions {
    pub simd: bool,
    pub loops: LoopPolicy,
    /// One-based locations of for/do keywords in the combined source.
    pub loop_at: std::collections::BTreeMap<(usize, usize), LoopPolicy>,
}

enum Body<'s> {
    Core(Core<'s>),
    Linked { normal: String, unfused: String },
}

pub fn compile(source: &str, target: Target) -> Result<Module<'_>> {
    compile_with_options(source, target, CodegenOptions::default())
}

/// Request the checked alias and protocol attributes for the SIMD backend.
/// The IR is still scalar and all original proof obligations are mandatory.
pub fn compile_for_simd(source: &str, target: Target) -> Result<Module<'_>> {
    compile_with_options(
        source,
        target,
        CodegenOptions {
            simd: true,
            ..Default::default()
        },
    )
}

/// Choose the representation after checking every finite proof copy.
pub fn compile_with_options(
    source: &str,
    target: Target,
    options: CodegenOptions,
) -> Result<Module<'_>> {
    compile_with_named_loops(source, target, options, &Default::default())
}

/// Resolve explicit loop labels against the parsed source, without granting
/// the caller any access to the verified graph or changing the normal options.
pub fn compile_with_named_loops<'s>(
    source: &'s str,
    target: Target,
    options: CodegenOptions,
    named: &std::collections::BTreeMap<String, LoopPolicy>,
) -> Result<Module<'s>> {
    compile_with_proof_groups(source, target, options, named, 1)
}

/// Keep every original claim. Only the solver query schedule changes.
pub fn compile_with_proof_groups<'s>(
    source: &'s str,
    target: Target,
    options: CodegenOptions,
    named: &std::collections::BTreeMap<String, LoopPolicy>,
    group_size: usize,
) -> Result<Module<'s>> {
    compile_with_requirements(source, target, false, options, named, group_size, &[])
        .map_err(|mut items| Box::new(items.pop().expect("nonempty diagnostics")))
}

/// Check independent procedures in source order. Parse errors stop the pass.
/// A partially checked module is never returned, even in this mode.
pub fn check_all(source: &str, target: Target) -> std::result::Result<Module<'_>, Vec<Diagnostic>> {
    check_all_grouped(source, target, 1)
}

pub fn check_all_grouped(
    source: &str,
    target: Target,
    group_size: usize,
) -> std::result::Result<Module<'_>, Vec<Diagnostic>> {
    compile_with_requirements(
        source,
        target,
        true,
        CodegenOptions::default(),
        &Default::default(),
        group_size,
        &[],
    )
}

struct Laws<'s, 'c> {
    group_size: usize,
    required: &'s [String],
    names: Option<&'s std::collections::BTreeMap<String, String>>,
    cache: Option<&'c mut revisions::Cache>,
}

/// Additional named laws are checked after all ordinary obligations.
/// The typed arena is still available here, including for linked modules.
pub fn compile_with_requirements<'s>(
    source: &'s str,
    target: Target,
    keep_going: bool,
    options: CodegenOptions,
    named: &std::collections::BTreeMap<String, LoopPolicy>,
    group_size: usize,
    required: &[String],
) -> std::result::Result<Module<'s>, Vec<Diagnostic>> {
    compile_request(
        source,
        target,
        keep_going,
        options,
        named,
        Laws {
            group_size,
            required,
            names: None,
            cache: None,
        },
    )
}

fn compile_request<'s>(
    source: &'s str,
    target: Target,
    keep_going: bool,
    options: CodegenOptions,
    named: &std::collections::BTreeMap<String, LoopPolicy>,
    laws: Laws<'_, '_>,
) -> std::result::Result<Module<'s>, Vec<Diagnostic>> {
    let first = lexer::Lexer::new(source)
        .next_token()
        .map_err(|e| vec![*e])?;
    if !(1..=8).contains(&laws.group_size) {
        return Err(vec![
            *first.error("E74", "claim groups must contain 1..8 conditions"),
        ]);
    }
    let linked = matches!(first.text, "module" | "use");
    let groups = !matches!(first.text, "proc" | "fn" | "internal") && source.contains("workspace");
    if linked || groups {
        let package = linked
            .then(|| namespaces::link(source))
            .transpose()
            .map_err(|e| vec![*e])?;
        // Every workspace parameter consumes a colon in the unexpanded
        // source. Store each projected name once for the lifetime of parsing,
        // checking and lowering, without leaking strings or changing the ABI.
        let slots = if groups {
            source.bytes().filter(|&b| b == b':').count()
        } else {
            0
        };
        let pool = Vec::from_iter((0..slots).map(|_| parser::NameSlot::new()));
        let lex = package.as_ref().map_or_else(
            || lexer::Lexer::new(source),
            |p| lexer::Lexer::prepared(&p.words),
        );
        let laws = Laws {
            names: package.as_ref().map(|p| &p.names),
            ..laws
        };
        let mut compiled = compile_unit(lex, &pool, target, keep_going, options, named, laws)
            .map_err(|mut errors| {
                if let Some(pkg) = &package {
                    for e in &mut errors {
                        pkg.locate(e);
                    }
                }
                errors
            })?;
        let normal = compiled.llvm_ir();
        let unfused = compiled.llvm_ir_unfused();
        for name in &mut compiled.symbols {
            if let Some(full) = package.as_ref().and_then(|p| p.names.get(name)) {
                *name = full.clone();
            }
        }
        for proof in &mut compiled.proofs {
            if let Some(full) = package.as_ref().and_then(|p| p.names.get(&proof.name)) {
                proof.name = full.clone();
            }
        }
        if let Some(pkg) = &package {
            for report in &mut compiled.costs {
                report.rename(&pkg.names);
            }
        }
        Ok(Module {
            body: Body::Linked { normal, unfused },
            symbols: compiled.symbols,
            proofs: compiled.proofs,
            costs: compiled.costs,
            squares: compiled.squares,
        })
    } else {
        compile_unit(
            lexer::Lexer::new(source),
            &[],
            target,
            keep_going,
            options,
            named,
            laws,
        )
    }
}

fn compile_unit<'s>(
    lex: lexer::Lexer<'s>,
    pool: &'s [parser::NameSlot],
    target: Target,
    keep_going: bool,
    mut options: CodegenOptions,
    named: &std::collections::BTreeMap<String, LoopPolicy>,
    laws: Laws<'_, '_>,
) -> std::result::Result<Module<'s>, Vec<Diagnostic>> {
    let program = if pool.is_empty() {
        parser::parse(lex)
    } else {
        parser::parse_with_storage(lex, pool)
    }
    .map_err(|e| vec![*e])?;
    let check::Verified {
        widths,
        proofs,
        costs,
    } = check::verify(&program, target, keep_going, laws.group_size, laws.cache)?;
    let squares = sumsq::check(&program, &widths, laws.required, laws.names)?;
    for (name, &policy) in named {
        let matches: Vec<_> = program
            .procs
            .iter()
            .filter_map(|p| p.loop_labels.get(name.as_str()))
            .collect();
        let [at] = matches.as_slice() else {
            return Err(vec![*program.procs[0].name.error(
                "E80",
                format!("expected one loop named {name}, found {}", matches.len()),
            )]);
        };
        if options
            .loop_at
            .insert((at.line, at.column), policy)
            .is_some()
        {
            return Err(vec![
                *at.error("E80", format!("duplicate loop override at {name}")),
            ]);
        }
    }
    if let Some((line, col)) = llvm::unmatched(&program, &options) {
        return Err(vec![
            *program.procs[0]
                .name
                .error("E80", format!("no loop at {line}:{col}")),
        ]);
    }
    let symbols = program
        .procs
        .iter()
        .filter(|p| !p.internal)
        .map(|p| p.name.text.to_string())
        .collect();
    Ok(Module {
        body: Body::Core(Core {
            program,
            widths,
            target,
            options,
        }),
        symbols,
        proofs,
        costs,
        squares,
    })
}

impl Module<'_> {
    /// Conservative counts before optimization, with one row per source location.
    pub fn cost_json(&self, name: Option<&str>) -> std::result::Result<String, String> {
        cost::json(&self.costs, name)
    }

    /// Only requested and structurally verified left folds are present.
    pub fn sumsq(&self, name: &str) -> Option<&SumSquares> {
        self.squares.get(name)
    }

    /// Only available after every declared contract has been proved.
    pub fn postconditions(&self) -> impl Iterator<Item = (&str, usize)> + '_ {
        self.proofs.iter().map(|p| (p.name.as_str(), p.count))
    }

    /// Walk successful proofs without a per-procedure name lookup or cloning SMT.
    pub fn proof_snapshots(&self) -> impl Iterator<Item = &ProofSnapshot> {
        self.proofs.iter()
    }

    /// Requirement clauses at entry and separate caller obligations.
    /// A single call can discharge more than one clause.
    pub fn call_obligations(&self, name: &str) -> Option<(usize, usize)> {
        self.proofs
            .iter()
            .find(|p| p.name == name)
            .map(|p| (p.entry_requirements, p.call_checks))
    }

    pub fn invariant_checks(&self, name: &str) -> Option<usize> {
        self.proofs
            .iter()
            .find(|p| p.name == name)
            .map(|p| p.invariant_checks)
    }

    pub fn proof_queries(&self, name: &str) -> Option<usize> {
        self.proofs
            .iter()
            .find(|p| p.name == name)
            .map(ProofSnapshot::solver_queries)
    }

    pub fn proof_logic(&self, name: &str) -> Option<&'static str> {
        self.proofs
            .iter()
            .find(|p| p.name == name)
            .map(ProofSnapshot::logic)
    }

    pub fn postconditions_smt2(&self) -> Result<Vec<(&str, String)>> {
        Ok(self
            .proofs
            .iter()
            .map(|p| (p.name.as_str(), p.query.clone()))
            .collect())
    }

    pub fn symbols(&self) -> impl Iterator<Item = &str> + '_ {
        self.symbols.iter().map(String::as_str)
    }

    pub fn llvm_ir(&self) -> String {
        match &self.body {
            Body::Core(core) => llvm::render(core, true),
            Body::Linked { normal, .. } => normal.clone(),
        }
    }

    pub fn llvm_ir_unfused(&self) -> String {
        match &self.body {
            Body::Core(core) => llvm::render(core, false),
            Body::Linked { unfused, .. } => unfused.clone(),
        }
    }
}
