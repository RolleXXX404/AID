//! Streaming frontend for the in-process proof table.
use aidc::{Target, revisions::ProofSession};
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::PathBuf;
use std::process::ExitCode;

const HELP: &str = "Usage: aidc-rs prove --incremental [--target NAME] [--group-claims 1..8]
       [--cache-bytes N] [--module FILE ...] [--require-sumsq NAME ...] SOURCE ...
Use - alone for NUL-separated UTF-8 revisions. One JSON line per request.";

struct Options {
    session: ProofSession,
    files: Vec<String>,
    modules: Vec<PathBuf>,
}

fn options(args: Vec<String>) -> Result<Options, String> {
    let mut group = 1;
    let mut capacity = 16 << 20;
    let mut target = Target::Aarch64;
    let mut required = Vec::new();
    let mut modules = Vec::new();
    let mut files = Vec::new();
    let mut incremental = false;
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        if arg == "--" {
            files.extend(args);
            break;
        }
        if arg == "--incremental" && !incremental {
            incremental = true;
            continue;
        }
        if !arg.starts_with('-') || arg == "-" {
            files.push(arg);
            continue;
        }
        let (key, inline) = arg
            .split_once('=')
            .map_or((arg.as_str(), None), |(k, v)| (k, Some(v.to_owned())));
        let value = inline.or_else(|| args.next()).ok_or(HELP)?;
        if value.starts_with("--") {
            return Err(HELP.into());
        }
        match key {
            "--group-claims" => group = value.parse().map_err(|_| HELP)?,
            "--cache-bytes" => capacity = value.parse().map_err(|_| HELP)?,
            "--target" => target = value.parse::<Target>()?,
            "--require-sumsq" => required.push(value),
            "--module" if value != "-" => modules.push(PathBuf::from(value)),
            _ => return Err(HELP.into()),
        }
    }
    if !incremental || files.is_empty() || files.len() > 1 && files.iter().any(|f| f == "-") {
        return Err(HELP.into());
    }
    Ok(Options {
        session: ProofSession::new(target, group, capacity, required)?,
        files,
        modules,
    })
}

fn normalized(src: String) -> String {
    src.replace("\r\n", "\n").replace('\r', "\n")
}

fn request(
    session: &mut ProofSession,
    modules: &[PathBuf],
    number: usize,
    path: &str,
    data: io::Result<Vec<u8>>,
) -> io::Result<(String, bool)> {
    let mut text = String::new();
    let mut sources = Vec::new();
    let mut line = 1;
    for file in modules {
        let part = normalized(fs::read_to_string(file)?);
        sources.push((line, file.display().to_string()));
        line += part.split('\n').count();
        text.push_str(&part);
        text.push('\n');
    }
    if !modules.is_empty() {
        sources.push((line, path.to_owned()));
    }
    let body = String::from_utf8(data?).map_err(io::Error::other)?;
    text.push_str(&normalized(body));
    Ok(match session.verify(&text) {
        Ok((_, report)) => (report.json(number), true),
        Err(error) => (error.json_sources(path, &sources), false),
    })
}

fn process(mut opts: Options) -> io::Result<ExitCode> {
    let mut count = 0;
    let mut ok = true;
    let mut output = io::stdout().lock();
    let mut submit = |path: &str, data: io::Result<Vec<u8>>| -> io::Result<()> {
        count += 1;
        let (value, verified) = request(&mut opts.session, &opts.modules, count, path, data)
            .unwrap_or_else(|_| {
                (
                    r#"{"message":"cannot read UTF-8 source or module"}"#.into(),
                    false,
                )
            });
        if verified {
            writeln!(output, "{value}")?;
        } else {
            ok = false;
            writeln!(
                output,
                r#"{{"format":"aid.incremental","version":1,"request":{count},"ok":false,"error":{value}}}"#
            )?;
        }
        output.flush()
    };
    if opts.files[0] == "-" {
        for input in io::stdin().lock().split(0) {
            submit("-", Ok(input?))?;
        }
    } else {
        for file in opts.files {
            submit(&file, fs::read(&file))?;
        }
    }
    if count == 0 {
        return Err(io::Error::other("empty revision stream"));
    }
    Ok(if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

pub(super) fn main() -> ExitCode {
    let args = std::env::args_os()
        .skip(2)
        .map(|a| {
            a.into_string()
                .map_err(|_| "expected UTF-8 arguments".to_string())
        })
        .collect::<Result<Vec<_>, _>>();
    if let Ok(ref words) = args
        && words.iter().any(|s| s == "-h" || s == "--help")
    {
        println!("{HELP}");
        return ExitCode::SUCCESS;
    }
    match args.and_then(options) {
        Err(why) => {
            eprintln!("{why}");
            ExitCode::from(2)
        }
        Ok(opts) => process(opts).unwrap_or_else(|e| {
            eprintln!("{e}");
            ExitCode::FAILURE
        }),
    }
}
