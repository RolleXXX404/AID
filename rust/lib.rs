//! Safe, dependency-free experimental front end for AID Language.
mod ast;
mod check;
mod diagnostic;
mod lexer;
mod llvm;
mod parser;
mod post;
mod solver;

pub use diagnostic::{CallFailure, Counterexample, Diagnostic, Note, explain};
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

/// A complete checked source file. The syntax tree borrows names from the input.
pub struct Module<'s> {
    program: ast::Program<'s>,
    proofs: Vec<post::Snapshot<'s>>,
    widths: Vec<u8>,
    target: Target,
}

pub fn compile(source: &str, target: Target) -> Result<Module<'_>> {
    compile_inner(source, target, false)
        .map_err(|mut items| Box::new(items.pop().expect("nonempty diagnostics")))
}

/// Check independent procedures in source order. Parse errors stop the pass.
/// A partially checked module is never returned, even in this mode.
pub fn check_all(source: &str, target: Target) -> std::result::Result<Module<'_>, Vec<Diagnostic>> {
    compile_inner(source, target, true)
}

fn compile_inner(
    source: &str,
    target: Target,
    keep_going: bool,
) -> std::result::Result<Module<'_>, Vec<Diagnostic>> {
    let program = parser::parse(source).map_err(|error| vec![*error])?;
    let check::Verified { widths, proofs } = check::verify(&program, target, keep_going)?;
    Ok(Module {
        program,
        proofs,
        widths,
        target,
    })
}

impl<'s> Module<'s> {
    /// Only available after every declared postcondition has been proved.
    pub fn postconditions(&self) -> impl Iterator<Item = (&'s str, usize)> + '_ {
        self.proofs.iter().map(|p| (p.name, p.count))
    }

    pub fn postconditions_smt2(&self) -> Result<Vec<(&str, String)>> {
        Ok(self
            .proofs
            .iter()
            .map(|p| (p.name, p.query.clone()))
            .collect())
    }

    pub fn symbols(&self) -> impl Iterator<Item = &'s str> + '_ {
        self.program
            .procs
            .iter()
            .filter(|p| !p.internal)
            .map(|p| p.name.text)
    }

    pub fn llvm_ir(&self) -> String {
        llvm::render(self, true)
    }

    /// Reference path for differential validation of the capacity predicate.
    pub fn llvm_ir_unfused(&self) -> String {
        llvm::render(self, false)
    }
}
