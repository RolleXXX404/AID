//! CLI for the independent front end. The output is textual, never a native executable.
use std::collections::BTreeMap;
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use aidc::{CodegenOptions, LoopPolicy, Target, compile_with_requirements, explain};
mod revision_cli;

const HELP: &str = "aidc-rs (experimental AID Language front end)
Usage: aidc-rs <check|cost|raw|prove> FILE [--target aarch64|riscv64|x86_64|wasm32] [-o FILE]
              [--module FILE ...] [--diagnostic-format text|json] [--no-guard-fusion]
              [--dump-unknown NEW_FILE] [--group-claims 1..8] [--require-sumsq NAME ...]
       aidc-rs explain ERROR_CODE
       aidc-rs guide [TOPIC|ERROR_CODE|--search WORD ...] [--json|--example]
       aidc-rs prove --incremental SOURCE ... [--cache-bytes N]
  check   Validate the source and print its procedure names [--keep-going]
  cost    Check the source and report static call and traversal budgets [--proc NAME]
  raw     Emit textual IR before LLVM optimization [--simd[=auto|neon|sse2|avx2|rvv|simd128]]
          [--loops expand|auto|keep|2|4|8|16] [--loop-at LABEL=POLICY | LINE:COLUMN=POLICY ...]
          [--window PROC.ARG=ROWSxCOLUMNS ...]
  prove   Check contracts and print a summary [--proc NAME] [--format json|smt2]
Use - as FILE to read standard input. The default target is aarch64.";

#[derive(PartialEq)]
enum Action {
    Check,
    Cost,
    Raw,
    Prove,
}

struct Options {
    action: Action,
    group_size: usize,
    json_diagnostics: bool,
    keep_going: bool,
    smt2: bool,
    proc: Option<String>,
    fuse_guards: bool,
    simd: bool,
    loops: LoopPolicy,
    loop_at: BTreeMap<(usize, usize), LoopPolicy>,
    named: BTreeMap<String, LoopPolicy>,
    sums: Vec<String>,
    windows: Vec<String>,
    input: PathBuf,
    modules: Vec<PathBuf>,
    target: Target,
    output: Option<PathBuf>,
    dump_unknown: Option<PathBuf>,
}

fn options() -> Result<Option<Options>, String> {
    let mut args = env::args_os().skip(1).peekable();
    let action = match args.next().as_deref().and_then(OsStr::to_str) {
        Some("-h" | "--help") => {
            println!("{HELP}");
            return Ok(None);
        }
        Some("-V" | "--version") => {
            println!("aidc-rs {}", env!("CARGO_PKG_VERSION"));
            return Ok(None);
        }
        Some("guide") => {
            let words = args
                .map(|s| {
                    s.into_string()
                        .map_err(|_| "expected UTF-8 guide arguments")
                })
                .collect::<Result<Vec<_>, _>>()?;
            let text = aidc::guide::render(&words)?;
            io::stdout()
                .write_all(text.as_bytes())
                .map_err(|e| e.to_string())?;
            return Ok(None);
        }
        Some("explain") => {
            let code = args
                .next()
                .and_then(|s| s.into_string().ok())
                .ok_or("missing error code")?;
            if args.next().is_some() {
                return Err("expected one error code".into());
            }
            let text = explain(&code).ok_or("unknown error code")?;
            println!("{code} {text}");
            return Ok(None);
        }
        Some("raw") => Action::Raw,
        Some("check") => Action::Check,
        Some("cost") => Action::Cost,
        Some("prove") => Action::Prove,
        _ => return Err(HELP.into()),
    };
    let mut input = None;
    let mut modules = Vec::new();
    let mut output = None;
    let mut dump_unknown = None;
    let mut fuse_guards = true;
    let mut simd = None;
    let mut loops = LoopPolicy::Expand;
    let mut loop_at = BTreeMap::new();
    let mut named = BTreeMap::new();
    let mut sums = Vec::new();
    let mut windows = Vec::new();
    let mut json_diagnostics = false;
    let mut keep_going = false;
    let mut group_size = 1;
    let mut smt2 = false;
    let mut proc = None;
    let mut target = Target::Aarch64;
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--module") => {
                modules.push(PathBuf::from(args.next().ok_or("missing module file")?))
            }
            Some(s) if s.starts_with("--module=") => modules.push(PathBuf::from(&s[9..])),
            Some("--keep-going") if action == Action::Check => keep_going = true,
            Some(s) if s == "--require-sumsq" || s.starts_with("--require-sumsq=") => {
                let name = s
                    .strip_prefix("--require-sumsq=")
                    .map(String::from)
                    .or_else(|| args.next()?.into_string().ok())
                    .filter(|s| !s.is_empty())
                    .ok_or("missing sum of squares function")?;
                sums.push(name);
            }
            Some(s) if s == "--group-claims" || s.starts_with("--group-claims=") => {
                group_size = s
                    .strip_prefix("--group-claims=")
                    .map(String::from)
                    .or_else(|| args.next()?.into_string().ok())
                    .and_then(|v| v.parse::<usize>().ok())
                    .filter(|n| (1..=8).contains(n))
                    .ok_or("claim groups must contain 1..8 conditions")?;
            }
            Some("--dump-unknown") => {
                dump_unknown = Some(PathBuf::from(args.next().ok_or("missing diagnostic path")?));
            }
            Some(s) if s.starts_with("--dump-unknown=") => {
                dump_unknown = Some(PathBuf::from(&s["--dump-unknown=".len()..]));
            }
            Some(s) if s == "--diagnostic-format" || s.starts_with("--diagnostic-format=") => {
                let value = s
                    .strip_prefix("--diagnostic-format=")
                    .map(String::from)
                    .or_else(|| args.next()?.into_string().ok());
                json_diagnostics = match value.as_deref() {
                    Some("json") => true,
                    Some("text") => false,
                    _ => return Err("expected --diagnostic-format text or json".into()),
                };
            }
            Some(s)
                if matches!(action, Action::Prove | Action::Cost)
                    && (s == "--format" || s.starts_with("--format=")) =>
            {
                let value = s
                    .strip_prefix("--format=")
                    .map(String::from)
                    .or_else(|| args.next()?.into_string().ok());
                smt2 = match value.as_deref() {
                    Some("smt2") if action == Action::Prove => true,
                    Some("json") => false,
                    _ if action == Action::Cost => return Err("cost expects --format json".into()),
                    _ => return Err("expected --format json or smt2".into()),
                };
            }
            Some("--proc") if matches!(action, Action::Prove | Action::Cost) => {
                proc = Some(
                    args.next()
                        .and_then(|s| s.into_string().ok())
                        .ok_or("missing procedure name")?,
                );
            }
            Some(s)
                if matches!(action, Action::Prove | Action::Cost) && s.starts_with("--proc=") =>
            {
                proc = Some(s[7..].to_string())
            }
            Some("--no-guard-fusion") => fuse_guards = false,
            Some(s) if action == Action::Raw && (s == "--window" || s.starts_with("--window=")) => {
                windows.push(
                    s.strip_prefix("--window=")
                        .map(str::to_string)
                        .or_else(|| args.next()?.into_string().ok())
                        .ok_or("missing window specification")?,
                );
            }
            Some(s)
                if action == Action::Raw && (s == "--loop-at" || s.starts_with("--loop-at=")) =>
            {
                let error = "expected --loop-at LINE:COLUMN=POLICY";
                let option = s
                    .strip_prefix("--loop-at=")
                    .map(String::from)
                    .or_else(|| args.next()?.into_string().ok())
                    .ok_or(error)?;
                let (location, name) = option.split_once('=').ok_or(error)?;
                if location.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                    && location
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || c == b'_')
                {
                    if named.insert(location.to_owned(), name.parse()?).is_some() {
                        return Err(format!("duplicate loop override at {location}"));
                    }
                    continue;
                }
                let (line, col) = location.split_once(':').ok_or(error)?;
                let coordinate = |part: &str| {
                    if part.starts_with('0') || !part.bytes().all(|c| c.is_ascii_digit()) {
                        return Err(error);
                    }
                    part.parse::<usize>().map_err(|_| error)
                };
                let key = (coordinate(line)?, coordinate(col)?);
                if loop_at.insert(key, name.parse()?).is_some() {
                    return Err(format!("duplicate loop override at {location}"));
                }
            }
            Some(s) if action == Action::Raw && (s == "--loops" || s.starts_with("--loops=")) => {
                let name = s
                    .strip_prefix("--loops=")
                    .map(String::from)
                    .or_else(|| args.next()?.into_string().ok())
                    .ok_or("missing loop policy")?;
                loops = name.parse()?;
            }
            Some(s) if action == Action::Raw && (s == "--simd" || s.starts_with("--simd=")) => {
                let value = if let Some(name) = s.strip_prefix("--simd=") {
                    name.to_owned()
                } else if let Some(arg) = args.next_if(|item| {
                    matches!(
                        item.to_str(),
                        Some("auto" | "neon" | "sse2" | "avx2" | "rvv" | "simd128")
                    )
                }) {
                    arg.into_string().unwrap()
                } else {
                    "auto".to_owned()
                };
                simd = Some(value);
            }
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
    if let Some(name) = &simd
        && !matches!(
            (target, name.as_str()),
            (_, "auto")
                | (Target::Aarch64, "neon")
                | (Target::Riscv64, "rvv")
                | (Target::X86_64, "sse2" | "avx2")
                | (Target::Wasm32, "simd128")
        )
    {
        return Err(format!("invalid SIMD profile {name} for this target"));
    }
    Ok(Some(Options {
        action,
        group_size,
        json_diagnostics,
        keep_going,
        smt2,
        proc,
        fuse_guards,
        simd: simd.is_some(),
        loops,
        loop_at,
        named,
        sums,
        windows,
        input: input.ok_or("missing source path")?,
        modules,
        target,
        output,
        dump_unknown,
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

fn dump_unknown(errors: &mut [aidc::Diagnostic], path: Option<&Path>) {
    let Some(path) = path else { return };
    for error in errors {
        let Some(proof) = &error.proof else { continue };
        let mut create = fs::OpenOptions::new();
        create.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            create.mode(0o600);
        }
        if let Err(why) = create
            .open(path)
            .and_then(|mut file| file.write_all(proof.diagnostic_smt2().as_bytes()))
        {
            error.notes.push(aidc::Note {
                line: error.line,
                column: error.column,
                end_column: error.end_column,
                message: format!(
                    "cannot write UNKNOWN diagnostic to {}: {why}",
                    path.display()
                ),
            });
        }
        break;
    }
}

fn write_proof(
    out: &mut String,
    proof: &aidc::ProofSnapshot,
    group: usize,
    law: Option<&aidc::SumSquares>,
) {
    use std::fmt::Write as _;
    // A qualified procedure name consists only of ASCII identifiers and ::.
    write!(
        out,
        r#"{{"procedure":"{}","status":"proved","logic":"{}","conditions":{}"#,
        proof.name,
        proof.logic(),
        proof.count
    )
    .unwrap();
    let entry = proof.entry_requirements;
    let checks = proof.call_checks;
    if entry != 0 || checks != 0 {
        let sat = if entry > 0 { "true" } else { "null" };
        write!(
            out,
            r#","entry_requirements":{entry},"call_checks":{checks},"entry_sat":{sat}"#
        )
        .unwrap();
    }
    if group > 1 {
        write!(
            out,
            r#","group_size":{group},"solver_queries":{}"#,
            proof.solver_queries()
        )
        .unwrap();
    }
    if proof.invariant_checks != 0 {
        write!(out, r#","invariant_checks":{}"#, proof.invariant_checks).unwrap();
    }
    if let Some(ordered) = law {
        write!(out, r#","sumsq":{}"#, ordered.json()).unwrap();
    }
    out.push('}');
}

fn execute(options: Options) -> Result<(), String> {
    let path = options.input.display();
    let stdin = options.input == Path::new("-");
    if let (Some(out), Some(dump)) = (&options.output, &options.dump_unknown) {
        let parent = |p: &Path| {
            p.parent()
                .filter(|d| !d.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."))
                .canonicalize()
        };
        if same_file(out, dump)
            || (out.file_name() == dump.file_name()
                && matches!((parent(out), parent(dump)), (Ok(a),Ok(b)) if a == b))
        {
            return Err(
                "the UNKNOWN diagnostic and compilation output must have different paths".into(),
            );
        }
    }
    if let Some(out) = &options.output
        && ((!stdin && same_file(&options.input, out))
            || options.modules.iter().any(|p| same_file(p, out)))
    {
        return Err("refusing to overwrite the input source".into());
    }
    // A shell may have redirected a regular input file. Compare the
    // actual descriptor before opening an output alias for writing.
    #[cfg(unix)]
    if stdin
        && let Some(out) = &options.output
        && out.is_file()
    {
        use std::os::fd::AsFd;
        use std::os::unix::fs::MetadataExt;
        let input = io::stdin()
            .as_fd()
            .try_clone_to_owned()
            .and_then(|fd| fs::File::from(fd).metadata())
            .map_err(|e| format!("stdin: {e}"))?;
        let output = out
            .metadata()
            .map_err(|e| format!("{}: {e}", out.display()))?;
        if (input.dev(), input.ino()) == (output.dev(), output.ino()) {
            return Err("refusing to overwrite the input source".into());
        }
    }
    let main_source = if stdin {
        io::read_to_string(io::stdin())
    } else {
        fs::read_to_string(&options.input)
    }
    .map_err(|e| format!("{path}: {e}"))?;
    let mut sources = Vec::new();
    let mut text = String::new();
    let mut line = 1;
    for file in &options.modules {
        let name = file.display().to_string();
        let content = fs::read_to_string(file)
            .map_err(|e| format!("{name}: {e}"))?
            .replace("\r\n", "\n")
            .replace('\r', "\n");
        sources.push((line, name));
        line += content.split('\n').count();
        text.push_str(&content);
        text.push('\n');
    }
    if !sources.is_empty() {
        sources.push((line, path.to_string()));
    }
    text.push_str(&main_source.replace("\r\n", "\n").replace('\r', "\n"));
    let diagnostics = |e: &aidc::Diagnostic| {
        let name = path.to_string();
        if options.json_diagnostics {
            e.json_sources(&name, &sources)
        } else {
            e.text_sources(&name, &text, &sources)
        }
    };
    let module = compile_with_requirements(
        &text,
        options.target,
        options.keep_going,
        CodegenOptions {
            simd: options.simd,
            loops: options.loops,
            loop_at: options.loop_at,
        },
        &options.named,
        options.group_size,
        &options.sums,
    )
    .map_err(|mut errors| {
        dump_unknown(&mut errors, options.dump_unknown.as_deref());
        if !options.keep_going {
            return diagnostics(errors.last().expect("nonempty diagnostics"));
        }
        let items = errors.iter().map(diagnostics).collect::<Vec<_>>();
        if options.json_diagnostics {
            format!("[{}]", items.join(", "))
        } else {
            items.join("\n\n")
        }
    })?;
    let result = if options.action == Action::Raw {
        if !options.windows.is_empty() {
            module.window_ir(&options.windows, options.fuse_guards)?
        } else if options.fuse_guards {
            module.llvm_ir()
        } else {
            module.llvm_ir_unfused()
        }
    } else if options.action == Action::Cost {
        module.cost_json(options.proc.as_deref())?
    } else if options.action == Action::Prove {
        let selected = |name: &str| options.proc.as_deref().is_none_or(|n| n == name);
        let mut proofs = module
            .proof_snapshots()
            .filter(|p| selected(&p.name))
            .peekable();
        if proofs.peek().is_none() {
            return Err("no matching procedure with postconditions".into());
        }
        if options.smt2 {
            let only = proofs.next().expect("nonempty proof selection");
            if proofs.next().is_some() {
                return Err("select one procedure with --proc for SMT-LIB export".into());
            }
            only.query.clone()
        } else {
            let mut out = String::from("[");
            for (i, proof) in proofs.enumerate() {
                if i != 0 {
                    out.push_str(",\n");
                }
                write_proof(
                    &mut out,
                    proof,
                    options.group_size,
                    module.sumsq(&proof.name),
                );
            }
            out.push_str("]\n");
            out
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
    if env::args_os().nth(1).as_deref() == Some(OsStr::new("prove"))
        && env::args_os().skip(2).any(|s| s == "--incremental")
    {
        return revision_cli::main();
    }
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
