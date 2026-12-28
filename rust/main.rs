//! CLI for the independent front end. The output is textual, never a native executable.
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use aidc::{Target, compile};

const HELP: &str = "aidc-rs (experimental AID Language front end)
Usage: aidc-rs <check|raw> FILE [--target aarch64|riscv64|x86_64|wasm32] [--no-guard-fusion] [-o FILE]
  check   Validate the source and print its procedure names
  raw     Emit textual IR before the LLVM optimization pipeline
Use - as FILE to read standard input. The default target is aarch64.";

struct Options {
    raw: bool,
    fuse_guards: bool,
    input: PathBuf,
    target: Target,
    output: Option<PathBuf>,
}

fn options() -> Result<Option<Options>, String> {
    let mut args = env::args_os().skip(1);
    let raw = match args.next().as_deref().and_then(OsStr::to_str) {
        Some("-h" | "--help") => {
            println!("{HELP}");
            return Ok(None);
        }
        Some("-V" | "--version") => {
            println!("aidc-rs {}", env!("CARGO_PKG_VERSION"));
            return Ok(None);
        }
        Some("raw") => true,
        Some("check") => false,
        _ => return Err(HELP.into()),
    };
    let mut input = None;
    let mut output = None;
    let mut fuse_guards = true;
    let mut target = Target::Aarch64;
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--no-guard-fusion") => fuse_guards = false,
            Some("-o" | "--out") => {
                output = Some(PathBuf::from(args.next().ok_or("missing output path")?));
            }
            Some("--target") => {
                let name = args.next().ok_or("missing target name")?;
                target = name.to_str().ok_or("invalid target name")?.parse()?;
            }
            Some(s) if s.starts_with("--target=") => target = s[9..].parse()?,
            Some(s) if s != "-" && s.starts_with('-') => return Err(format!("unknown option {s}")),
            _ if input.is_none() => input = Some(PathBuf::from(arg)),
            _ => return Err("expected one source path".into()),
        }
    }
    Ok(Some(Options {
        raw,
        fuse_guards,
        input: input.ok_or("missing source path")?,
        target,
        output,
    }))
}

fn same_file(input: &Path, output: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if let (Ok(a), Ok(b)) = (input.metadata(), output.metadata()) {
            return (a.dev(), a.ino()) == (b.dev(), b.ino());
        }
    }
    input == output || matches!((input.canonicalize(),output.canonicalize()),(Ok(a),Ok(b)) if a==b)
}

fn execute(options: Options) -> Result<(), String> {
    let path = options.input.display();
    let stdin = options.input == Path::new("-");
    if !stdin
        && let Some(out) = &options.output
        && same_file(&options.input, out)
    {
        return Err("refusing to overwrite the input source".into());
    }
    let text = if stdin {
        io::read_to_string(io::stdin())
    } else {
        fs::read_to_string(&options.input)
    }
    .map_err(|e| format!("{path}: {e}"))?;
    let text = text.replace("\r\n", "\n").replace('\r', "\n");
    let module = compile(&text, options.target).map_err(|e| format!("{path}:{e}"))?;
    let result = if options.raw {
        if options.fuse_guards {
            module.llvm_ir()
        } else {
            module.llvm_ir_unfused()
        }
    } else {
        format!("OK: {}\n", module.symbols().collect::<Vec<_>>().join(", "))
    };
    if let Some(out) = options.output {
        fs::write(&out, result).map_err(|e| format!("{}: {e}", out.display()))
    } else {
        io::stdout()
            .lock()
            .write_all(result.as_bytes())
            .map_err(|e| e.to_string())
    }
}

fn main() -> ExitCode {
    match options() {
        Ok(None) => ExitCode::SUCCESS,
        Ok(Some(opts)) => match execute(opts) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        },
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}
