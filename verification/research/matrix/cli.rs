//! Standalone reference compiler for the optional matrix experiment.
use aidc::matrix_experiment::{Comparison, compare, compare_chain, specification};
use std::io::{self, Read};
use std::process::ExitCode;

fn read(path: &str) -> io::Result<String> {
    let input: Box<dyn Read> = if path == "-" {
        Box::new(io::stdin())
    } else {
        Box::new(std::fs::File::open(path)?)
    };
    let mut text = String::new();
    input.take(65_540).read_to_string(&mut text)?;
    Ok(text)
}

fn execute() -> io::Result<ExitCode> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (path, reference, consumer) = match args.as_slice() {
        [] => ("-", None, None),
        [file] => (file.as_str(), None, None),
        [mode, file, other] if mode == "--compare" && (file != "-" || other != "-") => {
            (file.as_str(), Some(other), None)
        }
        [mode, file, first, second] if mode == "--chain" && first != "-" && second != "-" => {
            (file.as_str(), Some(first), Some(second))
        }
        _ => {
            eprintln!(
                "usage: matrix-spec FILE | --compare FILE REFERENCE | --chain FUSED PRODUCER CONSUMER"
            );
            return Ok(ExitCode::from(2));
        }
    };
    let text = read(path)?;
    if let Some(other) = reference {
        let spec = read(other)?;
        let decision = if let Some(last) = consumer {
            compare_chain(&text, &spec, &read(last)?)
        } else {
            compare(&text, &spec)
        };
        return Ok(match decision {
            Ok(Comparison::Equivalent(script)) => {
                print!("{script}");
                ExitCode::SUCCESS
            }
            Ok(Comparison::Different(words)) => {
                let model = words
                    .iter()
                    .map(|(key, n)| format!(r#""{key}":"{n}""#))
                    .collect::<Vec<_>>()
                    .join(",");
                eprintln!(r#"{{"code":"M15","words":{{{model}}}}}"#);
                ExitCode::FAILURE
            }
            Err(err) => {
                let origin = if !matches!(err.code, "M10" | "M13" | "M14" | "M16")
                    && specification(&text).is_ok()
                {
                    if let Some(last) = consumer
                        && specification(&spec).is_ok()
                    {
                        last.as_str()
                    } else {
                        other.as_str()
                    }
                } else {
                    path
                };
                eprintln!("{}", err.json(origin));
                if err.code == "M13" {
                    ExitCode::from(2)
                } else {
                    ExitCode::FAILURE
                }
            }
        });
    }
    Ok(match specification(&text) {
        Ok(formula) => {
            print!("{formula}");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("{}", err.json(path));
            ExitCode::FAILURE
        }
    })
}

fn main() -> ExitCode {
    execute().unwrap_or_else(|e| {
        eprintln!("{e}");
        ExitCode::from(2)
    })
}
