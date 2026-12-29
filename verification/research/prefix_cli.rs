//! Opt-in driver. No new tokens in the language, and no prefix cost in aidc-rs.
use aidc::prefix_experiment::{Rule, check};
use std::fs::{File, read_to_string};
use std::io::Write;
use std::process::ExitCode;

fn run() -> Result<u8, String> {
    let mut args = std::env::args().skip(1).peekable();
    let export = if args.peek().is_some_and(|s| s == "--smt2") {
        args.next();
        Some(args.next().ok_or("expected an output path")?)
    } else {
        None
    };
    let path = args.next().ok_or("expected a source path")?;
    let name = args.next().ok_or("expected a procedure name")?;
    let args = args.collect::<Vec<_>>();
    let (rows, rest) = args.as_chunks::<6>();
    if rows.is_empty() || !rest.is_empty() {
        return Err(
            "prefix-proof [--smt2 NEW] FILE PROC (SIGNAL CEILING LO DROP_LAST GUARDED PREDICATE)+"
                .into(),
        );
    }
    let rules = rows
        .iter()
        .map(|row| {
            Ok(Rule {
                signal: row[0].clone(),
                ceiling: row[1].parse().map_err(|_| "invalid ceiling")?,
                lo: row[2].parse().map_err(|_| "invalid lo")?,
                drop_last: row[3].parse().map_err(|_| "invalid drop_last")?,
                guarded: row[4].parse().map_err(|_| "invalid guarded")?,
                predicate: row[5].clone(),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let source = read_to_string(&path).map_err(|e| e.to_string())?;
    let trial = match check(&source, &name, &rules) {
        Ok(trial) => trial,
        Err(diagnostic) => {
            eprintln!("{}", diagnostic.json(&path));
            return Ok(if diagnostic.code == "E74" { 2 } else { 1 });
        }
    };
    if let Some(output) = export {
        File::create_new(output)
            .and_then(|mut f| f.write_all(trial.smt.as_bytes()))
            .map_err(|e| e.to_string())?;
    }
    let common = format!("\"queries\":{},\"bytes\":{}", trial.count, trial.smt.len());
    if let Some(failure) = trial.failure {
        let index = failure.index.map_or("null".into(), |i| i.to_string());
        // Signal names have passed the ASCII identifier lexer. Decimal words
        // are strings so a JSON reader can replay the entire unsigned range.
        let trace = failure
            .trace
            .into_iter()
            .map(|(s, v)| format!("{{\"signal\":\"{s}\",\"value\":\"{v}\"}}"))
            .collect::<Vec<_>>()
            .join(",");
        println!(
            "{{\"status\":\"rejected\",{common},\"rule\":{},\"cause\":\"{}\",\"index\":{index},\"trace\":[{trace}]}}",
            failure.rule, failure.cause
        );
        Ok(1)
    } else {
        println!("{{\"status\":\"proved\",{common}}}");
        Ok(0)
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => ExitCode::from(code),
        Err(why) => {
            eprintln!("Invalid experiment: {why}");
            ExitCode::from(2)
        }
    }
}
