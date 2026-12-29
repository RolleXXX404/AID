//! Safe, dependency-free experimental front end for AID Language.
mod ast;
mod check;
mod diagnostic;
mod lexer;
mod llvm;
mod namespaces;
mod ownership;
mod parser;
mod post;
mod solver;

#[cfg(feature = "research-prefix")]
pub use post::prefix_experiment;

#[cfg(feature = "research-matrix")]
#[path = "../verification/research/matrix/spec.rs"]
pub mod matrix_experiment;

pub use diagnostic::{CallFailure, Counterexample, Diagnostic, InconclusiveProof, Note, explain};
pub use llvm::LoopPolicy;
use std::str::FromStr;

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
    proofs: Vec<(String, usize, String)>,
}

struct Core<'s> {
    program: ast::Program<'s>,
    widths: Vec<u8>,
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
    compile_inner(source, target, false, options)
        .map_err(|mut items| Box::new(items.pop().expect("nonempty diagnostics")))
}

/// Check independent procedures in source order. Parse errors stop the pass.
/// A partially checked module is never returned, even in this mode.
pub fn check_all(source: &str, target: Target) -> std::result::Result<Module<'_>, Vec<Diagnostic>> {
    compile_inner(source, target, true, CodegenOptions::default())
}

fn compile_inner(
    source: &str,
    target: Target,
    keep_going: bool,
    options: CodegenOptions,
) -> std::result::Result<Module<'_>, Vec<Diagnostic>> {
    let first = lexer::Lexer::new(source)
        .next_token()
        .map_err(|e| vec![*e])?;
    if matches!(first.text, "module" | "use") {
        let package = namespaces::link(source).map_err(|e| vec![*e])?;
        let mut compiled = compile_unit(
            lexer::Lexer::prepared(&package.words),
            target,
            keep_going,
            options,
        )
        .map_err(|mut errors| {
            for e in &mut errors {
                package.locate(e);
            }
            errors
        })?;
        let normal = compiled.llvm_ir();
        let unfused = compiled.llvm_ir_unfused();
        for name in &mut compiled.symbols {
            if let Some(full) = package.names.get(name) {
                *name = full.clone();
            }
        }
        for (name, _, _) in &mut compiled.proofs {
            if let Some(full) = package.names.get(name) {
                *name = full.clone();
            }
        }
        Ok(Module {
            body: Body::Linked { normal, unfused },
            symbols: compiled.symbols,
            proofs: compiled.proofs,
        })
    } else {
        compile_unit(lexer::Lexer::new(source), target, keep_going, options)
    }
}

fn compile_unit(
    lex: lexer::Lexer<'_>,
    target: Target,
    keep_going: bool,
    options: CodegenOptions,
) -> std::result::Result<Module<'_>, Vec<Diagnostic>> {
    let program = parser::parse(lex).map_err(|e| vec![*e])?;
    let check::Verified { widths, proofs } = check::verify(&program, target, keep_going)?;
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
    let proofs = proofs
        .into_iter()
        .map(|p| (p.name.to_owned(), p.count, p.query))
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
    })
}

impl Module<'_> {
    /// Only available after every declared contract has been proved.
    pub fn postconditions(&self) -> impl Iterator<Item = (&str, usize)> + '_ {
        self.proofs.iter().map(|(name, n, _)| (name.as_str(), *n))
    }

    pub fn postconditions_smt2(&self) -> Result<Vec<(&str, String)>> {
        Ok(self
            .proofs
            .iter()
            .map(|(name, _, query)| (name.as_str(), query.clone()))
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
