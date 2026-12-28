//! Safe, dependency-free experimental front end for AID Language.
mod ast;
mod check;
mod lexer;
mod llvm;
mod parser;

use std::fmt;
use std::str::FromStr;

const MAX_DEPTH: usize = 128;
pub type Result<T> = std::result::Result<T, Diagnostic>;

#[derive(Debug)]
pub struct Diagnostic {
    pub line: usize,
    pub column: usize,
    pub code: &'static str,
    pub message: String,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "{}:{}: {}: {}",
            self.line, self.column, self.code, self.message
        )
    }
}

impl std::error::Error for Diagnostic {}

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
    widths: Vec<u8>,
    target: Target,
}

pub fn compile(source: &str, target: Target) -> Result<Module<'_>> {
    let program = parser::parse(source)?;
    let widths = check::verify(&program, target)?;
    Ok(Module {
        program,
        widths,
        target,
    })
}

impl<'s> Module<'s> {
    pub fn symbols(&self) -> impl Iterator<Item = &'s str> + '_ {
        self.program.procs.iter().map(|p| p.name.text)
    }

    pub fn llvm_ir(&self) -> String {
        llvm::render(self, true)
    }

    /// Reference path for differential validation of the capacity predicate.
    pub fn llvm_ir_unfused(&self) -> String {
        llvm::render(self, false)
    }
}
