//! Only internally constructed QF_BV goes to the solver. External code and
//! user identifiers never appear in the SMT terms. Never accept unknown.
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::process::{Command, Stdio};

type Values = BTreeMap<String, u64>;
type Answer = Result<Option<(usize, Values)>, String>;

fn invoke(tool: &str, args: &[&str], input: &str) -> io::Result<String> {
    let mut child = Command::new(tool)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let result = child
        .stdin
        .take()
        .expect("piped input")
        .write_all(input.as_bytes());
    let output = child.wait_with_output()?;
    result?;
    if !output.status.success() || !output.stderr.is_empty() {
        let detail = String::from_utf8_lossy(&output.stderr);
        return Err(io::Error::other(format!("{tool}: {}", detail.trim())));
    }
    String::from_utf8(output.stdout).map_err(io::Error::other)
}

fn check_command(program: &str) -> &'static str {
    #[cfg(feature = "research-prefix")]
    if program.contains("; aid: external prefix experiment\n") {
        return "(check-sat-using qfbv)";
    }
    if program.contains("; aid: scalar joins\n") || program.contains("; aid: event order\n") {
        "(check-sat-using (then ctx-simplify solve-eqs qfbv))"
    } else {
        "(check-sat)"
    }
}

pub fn queries(program: &str, count: usize) -> String {
    queries_for(program, 0..count)
}

fn queries_for(program: &str, indices: std::ops::Range<usize>) -> String {
    let mut input = program.to_owned();
    let check = check_command(program);
    for index in indices {
        input.push_str(&format!(
            "(push 1)\n(assert (not claim{index}))\n{check}\n(pop 1)\n"
        ));
    }
    input
}

fn witness(index: usize, values: Values, names: &[String]) -> Answer {
    if values.len() != names.len() || names.iter().any(|key| !values.contains_key(key)) {
        return Err("incomplete solver model".to_string());
    }
    Ok(Some((index, values)))
}

// No unsafe FFI in the Rust compiler. A standalone z3 executable is sufficient.
// On machines with only libz3, the same small C API adapter as in aidc.py runs
// in isolated Python. It receives SMT-LIB, not AID source.
fn bridge(program: &str, indices: std::ops::Range<usize>, names: &[String]) -> Answer {
    let task = if indices.start == 0 {
        indices.end.to_string()
    } else {
        format!("replay {}", indices.start)
    };
    let input = format!("{task}\n{}\n{program}", names.join(" "));
    let out = invoke(
        "python3",
        &["-I", "-S", "-B", "-c", include_str!("../solver_bridge.py")],
        &input,
    )
    .map_err(|e| format!("need z3 or Python 3 with libz3.so.4: {e}"))?;
    if out.trim() == "unsat" {
        return Ok(None);
    }
    if out.trim() == "infeasible" {
        return Err("unsatisfiable precondition".into());
    }
    let mut fields = out.split_whitespace();
    if fields.next() != Some("sat") {
        return Err("inconclusive postcondition check".into());
    }
    let id = fields
        .next()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|i| indices.contains(i))
        .ok_or("missing failed clause")?;
    let mut values = Values::new();
    for item in fields {
        let (name, value) = item.split_once('=').ok_or("invalid model item")?;
        if values
            .insert(
                name.to_string(),
                value.parse().map_err(|_| "invalid value")?,
            )
            .is_some()
        {
            return Err("duplicate model item".into());
        }
    }
    witness(id, values, names)
}

pub fn solve(program: &str, count: usize, names: &[String]) -> Answer {
    check(program, 0..count, names)
}

/// Search for a shorter witness only after an actual rejection.
pub fn replay_claim(program: &str, index: usize, names: &[String]) -> Answer {
    check(program, index..index + 1, names)
}

fn check(program: &str, indices: std::ops::Range<usize>, names: &[String]) -> Answer {
    if indices.is_empty() {
        return Err("missing proof obligations".into());
    }
    let args = ["-in", "-smt2"];
    let result = match invoke("z3", &args, &queries_for(program, indices.clone())) {
        // A non-directory component of PATH may make execvp return ENOTDIR
        // when there is no executable. A solver that ran and failed must
        // still fail the build.
        Err(e)
            if matches!(
                e.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) =>
        {
            return bridge(program, indices, names);
        }
        Err(e) => return Err(format!("Z3 failed: {e}")),
        Ok(answer) => answer,
    };
    let mut replies = result.split_whitespace();
    let entry = program.contains("(check-sat)");
    if entry {
        match replies.next() {
            Some("sat") => {}
            Some("unsat") => return Err("unsatisfiable precondition".into()),
            _ => return Err("inconclusive entry feasibility check".into()),
        }
    }
    let results: Vec<_> = replies.collect();
    if results.len() != indices.len() {
        return Err("unexpected solver output".into());
    }
    for (index, status) in indices.zip(results) {
        match status {
            "unsat" => continue,
            "sat" => {}
            _ => return Err(format!("inconclusive postcondition check: {status}")),
        }
        let check = check_command(program);
        let query = format!(
            "{program}(assert (not claim{index}))\n{check}\n(get-value ({}))\n",
            names.join(" ")
        );
        let out = invoke("z3", &args, &query).map_err(|e| format!("model unavailable: {e}"))?;
        let normalized = out.replace(['(', ')'], " ");
        let mut fields = normalized.split_whitespace();
        if entry && fields.next() != Some("sat") {
            return Err("cannot replay entry feasibility check".into());
        }
        if fields.next() != Some("sat") {
            return Err("cannot replay solver model".into());
        }
        let mut values = Values::new();
        while let Some(key) = fields.next() {
            let hex = fields
                .next()
                .and_then(|v| v.strip_prefix("#x"))
                .ok_or("invalid witness")?;
            let value = u64::from_str_radix(hex, 16).map_err(|_| "expected unsigned model")?;
            if values.insert(key.to_owned(), value).is_some() {
                return Err("duplicate model item".into());
            }
        }
        return witness(index, values, names);
    }
    Ok(None)
}
