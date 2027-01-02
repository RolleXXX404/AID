//! Only internally constructed QF_BV or QF_FPBV goes to the solver. External code and
//! user identifiers never appear in the SMT terms. Never accept unknown.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::ops::Range;
use std::process::{Command, Stdio};

type Values = BTreeMap<String, u64>;
type Answer = Result<Option<(usize, Values)>, Failure>;
type Scheduled = Result<Option<Hit>, Failure>;

pub(crate) enum Hit {
    Member(usize, Values),
    Group(Range<usize>),
}

pub(crate) const TIMEOUT_MS: u32 = 5000;

#[derive(Debug)]
pub(crate) enum Failure {
    Infeasible,
    Unknown {
        index: Option<usize>,
        reason: Option<String>,
    },
    WitnessUnknown {
        claim: usize,
        index: Option<usize>,
        reason: Option<String>,
    },
    Error(String),
}

impl From<&str> for Failure {
    fn from(text: &str) -> Self {
        Self::Error(text.to_owned())
    }
}

impl From<String> for Failure {
    fn from(text: String) -> Self {
        Self::Error(text)
    }
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Infeasible => f.write_str("unsatisfiable precondition"),
            Self::Unknown { index: Some(n), .. } => write!(f, "unknown on claim {}", n + 1),
            Self::Unknown { index: None, .. } => f.write_str("unknown on entry feasibility"),
            Self::WitnessUnknown { claim, .. } => {
                write!(
                    f,
                    "unknown while confirming the witness of claim {}",
                    claim + 1
                )
            }
            Self::Error(text) => f.write_str(text),
        }
    }
}

fn invoke(tool: &str, args: &[&str], input: &str) -> io::Result<String> {
    let mut child = Command::new(tool)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // Z3 can reply to early clauses while we are still sending later ones.
    // Drain both output pipes concurrently with the write, or a full pipe
    // in each direction can block both processes indefinitely.
    let mut stdin = child.stdin.take().expect("piped input");
    let output = std::thread::scope(|scope| -> io::Result<_> {
        let writer = std::thread::Builder::new()
            .spawn_scoped(scope, move || stdin.write_all(input.as_bytes()));
        // Always reap the child, including on a failed spawn or broken pipe.
        let output = child.wait_with_output()?;
        writer?
            .join()
            .map_err(|_| io::Error::other("solver input thread failed"))??;
        Ok(output)
    })?;
    if !output.status.success() || !output.stderr.is_empty() {
        let detail = String::from_utf8_lossy(&output.stderr);
        return Err(io::Error::other(format!("{tool}: {}", detail.trim())));
    }
    String::from_utf8(output.stdout).map_err(io::Error::other)
}

// This selects a search order for the full QF_BV query. No assumption
// about the value of a product or any of its operands is introduced.
pub(crate) const PRODUCT_CHECK: &str = "(check-sat-using (then simplify propagate-values solve-eqs (using-params smt :phase_selection 0)))";

const BOUNDED_CONTEXT: &str =
    "(check-sat-using (then (using-params ctx-simplify :max-steps 5000) solve-eqs qfbv))";
// Simplify the Boolean structure before multiplication is bit-blasted.
// As with the other strategies, make a single choice before solving.
const PRODUCT_JOINS: &str =
    "(check-sat-using (then (using-params simplify :elim-and true) aig qfbv))";

const PRODUCT_DEPTH: usize = 16;
const PRODUCT_OR_COUNT: usize = 32;
const DIVISION_CHECK: &str =
    "(check-sat-using (then simplify (using-params ctx-simplify :max-steps 5000) solve-eqs qfbv))";
const CHAIN_CHECK: &str = concat!(
    "(check-sat-using (then simplify solve-eqs elim-uncnstr simplify ",
    "(using-params ctx-simplify :max-steps 5000) solve-eqs qfbv))",
);
const FLAT_CHECK: &str = "(check-sat-using (then simplify solve-eqs qfbv))";
const INDUCTION_DIVISION: &str = "(check-sat-using (then simplify solve-eqs smt))";
const SPLIT_CHECK: &str = concat!(
    "(check-sat-using (then simplify (using-params simplify :elim-and true) ",
    "(or-else split-clause skip) simplify solve-eqs qfbv))",
);
const DENSE_SELECTS: usize = 512;
const MIN_CLAIMS: usize = 8;

fn definitions(program: &str) -> impl Iterator<Item = (&str, &str)> {
    program
        .lines()
        .filter_map(|line| line.strip_prefix("(define-fun ")?.split_once(' '))
}

// Two definitions of the same signed division or remainder often arise
// in the checked body and the numerical postcondition. Let QF_BV simplify
// the common expression before lowering the circuit. No term is assumed.
fn repeated_signed_division(program: &str) -> bool {
    if !program.contains("(bvsrem ") && !program.contains("(bvsdiv ") {
        return false;
    }
    let mut seen = BTreeSet::new();
    definitions(program).any(|(_, body)| {
        body.strip_prefix("() (_ BitVec ")
            .and_then(|tail| tail.split_once(") "))
            .is_some_and(|(_, op)| op.starts_with("(bvsrem ") || op.starts_with("(bvsdiv "))
            && !seen.insert(body)
    })
}

fn symbols(body: &str) -> impl Iterator<Item = &str> {
    body.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
}

// Count dependent definitions with multiplication. Independent products
// do not extend the same chain, even if a later definition combines them.
fn long_product(program: &str) -> bool {
    if program.matches("(bvmul ").take(PRODUCT_DEPTH).count() < PRODUCT_DEPTH {
        return false;
    }
    let mut depth = BTreeMap::new();
    for (name, body) in definitions(program) {
        let parent = symbols(body)
            .filter_map(|s| depth.get(s))
            .copied()
            .max()
            .unwrap_or(0);
        let value = parent + usize::from(body.contains("(bvmul "));
        if value >= PRODUCT_DEPTH {
            return true;
        }
        if value != 0 {
            depth.insert(name, value);
        }
    }
    false
}

fn multiplies_difference(program: &str) -> bool {
    if !program.contains("(bvsub (_ bv") || !program.contains("(bvmul ") {
        return false;
    }
    let mut operands = std::collections::BTreeSet::new();
    for (name, body) in definitions(program) {
        if body.contains("(bvmul ") && symbols(body).any(|s| operands.contains(s)) {
            return true;
        }
        let alias = body
            .strip_prefix("() (_ BitVec ")
            .and_then(|line| line.split_once(") "))
            .filter(|(width, _)| !width.is_empty() && width.bytes().all(|c| c.is_ascii_digit()))
            .and_then(|(_, rhs)| rhs.strip_suffix(')'));
        if body.contains("(bvsub (_ bv") || alias.is_some_and(|rhs| operands.contains(rhs)) {
            operands.insert(name);
        }
    }
    false
}

// Each line defines one term over earlier names. Count visits to ite and
// Boolean or separately. Reconverging branches can double the number of
// visits to a shared path condition without duplicating any scalar ite.
// Never build the expanded tree. Only preprocessing depends on this.
fn large_context(program: &str) -> bool {
    let mut weights = BTreeMap::<_, (u32, u32)>::new();
    for (name, body) in definitions(program) {
        let (mut selects, mut joins) = (0, 0);
        for symbol in symbols(body) {
            match symbol {
                "ite" => selects += 1,
                "or" => joins += 1,
                _ => {
                    if let Some(&(a, b)) = weights.get(symbol) {
                        selects += a;
                        joins += b;
                    }
                }
            }
            if selects > 1024 || joins > 1024 {
                return true;
            }
        }
        if selects != 0 || joins != 0 {
            weights.insert(name, (selects, joins));
        }
    }
    false
}

const FP_MEMBER_CHECK: &str = concat!(
    "(check-sat-using (then (or-else split-clause skip) simplify propagate-values solve-eqs ",
    "simplify fpa2bv simplify solve-eqs qfbv))"
);

pub(crate) fn check_command(program: &str) -> &'static str {
    if program.starts_with("(set-logic QF_FPBV)") {
        if program.contains("; aid: fp pointwise\n")
            || program.contains("; aid: guarded FP loop\n")
            || program.contains("; aid: scalar quotients\n")
        {
            return concat!(
                "(check-sat-using (or-else (then simplify bit-blast sat fail-if-undecided) ",
                "(then (or-else split-clause skip) simplify propagate-values solve-eqs propagate-values propagate-bv-bounds simplify ",
                "fpa2bv simplify solve-eqs ackermannize_bv simplify bit-blast sat)))"
            );
        }
        if program.contains("(fp.mul ")
            && (program.contains("(_ fp.to_ubv ") || program.contains("(_ fp.to_sbv "))
        {
            // A partial propositional goal cannot replace the FP formula.
            // This is one check, with the original timeout and model checks.
            return concat!(
                "(check-sat-using (then simplify (or-else (then sat-preprocess fail-if-undecided) skip) ",
                "ctx-simplify aig simplify ctx-simplify fpa2bv simplify solve-eqs ackermannize_bv simplify bit-blast sat))"
            );
        }
        if program.contains("; aid: fp prefix members\n") {
            return FP_MEMBER_CHECK;
        }
        return "(check-sat-using (then simplify fpa2bv simplify solve-eqs qfbv))";
    }
    #[cfg(feature = "research-matrix")]
    if program.contains("; aid: matrix clamped products\n") {
        return "(check-sat-using (then (using-params simplify :bv-sort-ac true) solve-eqs qfbv))";
    }
    #[cfg(feature = "research-prefix")]
    if program.contains("; aid: external prefix experiment\n") {
        return "(check-sat-using qfbv)";
    }
    if program.contains("; aid: indexed history\n")
        && !program.contains("; aid: symbolic product\n")
    {
        return "(check-sat-using qfbv)";
    }
    let scalar = program.contains("; aid: scalar joins\n");
    if scalar || program.contains("; aid: event order\n") {
        if scalar
            && program.contains("; aid: induction only\n")
            && !program.contains("; aid: event order\n")
            && !program.contains("; aid: symbolic product\n")
            && program.contains("(bvsdiv ")
            && program.contains("(bvmul ")
        {
            return INDUCTION_DIVISION;
        }
        let large = large_context(program);
        if scalar
            && program.contains("(bvmul ")
            && !program.contains("; aid: symbolic product\n")
            && (large || program.matches("(or ").take(PRODUCT_OR_COUNT).count() == PRODUCT_OR_COUNT)
        {
            return PRODUCT_JOINS;
        }
        if large
            || (program.contains("; aid: event order\n")
                && program.matches("(ite ").take(64).count() == 64)
        {
            return BOUNDED_CONTEXT;
        }
        // Avoid repeated contextual expansion of integer exit selections.
        if scalar
            && !program.contains("; aid: event order\n")
            && !program.contains("(bvmul ")
            && program
                .matches("(define-fun claim")
                .take(MIN_CLAIMS)
                .count()
                == MIN_CLAIMS
            && program.matches("(ite ").take(DENSE_SELECTS).count() == DENSE_SELECTS
        {
            return FLAT_CHECK;
        }
        "(check-sat-using (then ctx-simplify solve-eqs qfbv))"
    } else if program.contains("; aid: symbolic product\n") {
        PRODUCT_CHECK
    } else if program.contains("(bvudiv ") && program.contains("(bvmul ") {
        DIVISION_CHECK
    } else if long_product(program) {
        CHAIN_CHECK
    } else if multiplies_difference(program) {
        "(check-sat-using (then simplify solve-eqs simplify qfbv))"
    } else if repeated_signed_division(program) {
        DIVISION_CHECK
    } else {
        "(check-sat)"
    }
}

pub fn queries(program: &str, count: usize) -> String {
    queries_for(program, 0..count, None)
}

pub(crate) struct Groups {
    size: usize,
    leading: usize,
    count: usize,
    pub spans: Vec<Range<usize>>,
}

impl Groups {
    pub fn new(count: usize, leading: usize, size: usize) -> Result<Option<Self>, &'static str> {
        if count == 0 || leading > count || !(1..=8).contains(&size) {
            return Err("invalid proof grouping");
        }
        if size == 1 || count - leading < 2 {
            return Ok(None);
        }
        let mut spans = Vec::new();
        let mut first = 0;
        while first < count {
            let end = (first + if first < leading { 1 } else { size }).min(count);
            spans.push(first..end);
            first = end;
        }
        Ok(Some(Self {
            size,
            leading,
            count,
            spans,
        }))
    }
}

pub(crate) fn plan_command(program: &str, groups: Option<&Groups>) -> &'static str {
    let basic = check_command(program);
    let Some(plan) = groups else { return basic };
    if !program.starts_with("(set-logic QF_BV)") {
        return basic;
    }
    let claims = program.matches("(define-fun claim").count();
    if claims < MIN_CLAIMS {
        return basic;
    }
    // The complete group and its definedness checks remain one assertion.
    // split-clause is preprocessing inside one solver request and timeout.
    if basic == CHAIN_CHECK {
        return SPLIT_CHECK;
    }
    if basic == "(check-sat)" && program.matches("(ite ").count() >= DENSE_SELECTS.max(32 * claims)
    {
        return SPLIT_CHECK;
    }
    let width = plan.size.min(plan.count - plan.leading);
    if width >= 6
        && basic == BOUNDED_CONTEXT
        && program.contains("; aid: event order\n")
        && !program.contains("; aid: scalar joins\n")
        && !large_context(program)
        && definitions(program).any(|(_, body)| body.matches("(ite ").take(8).count() == 8)
    {
        return SPLIT_CHECK;
    }
    basic
}

fn selector(index: usize, groups: Option<&Groups>) -> String {
    let span = groups.map_or(index..index + 1, |g| g.spans[index].clone());
    if span.len() == 1 {
        return format!("claim{}", span.start);
    }
    let mut term = String::from("(and");
    for i in span {
        term.push_str(&format!(" claim{i}"));
    }
    term.push(')');
    term
}

// A scope marker alone is insufficient. Verify the common antecedent on
// every generated definition before exposing it at a group boundary.
fn shared_premises(program: &str, stop: usize) -> bool {
    if !program.contains("; aid: scoped premises\n")
        || !program.contains("(define-fun premises () Bool ")
    {
        return false;
    }
    let mut count = 0;
    for line in program
        .lines()
        .filter(|s| s.starts_with("(define-fun claim"))
    {
        if !line.starts_with(&format!("(define-fun claim{count} () Bool (=> premises ")) {
            return false;
        }
        count += 1;
    }
    stop > 0 && count >= stop
}

pub(crate) fn queries_for(program: &str, indices: Range<usize>, groups: Option<&Groups>) -> String {
    let mut input = program.to_owned();
    let check = plan_command(program, groups);
    let shared = groups.is_some_and(|g| shared_premises(program, g.count));
    for index in indices {
        let group = groups.map(|g| &g.spans[index]).filter(|s| s.len() > 1);
        let failure = if check == FP_MEMBER_CHECK
            && let Some(span) = group
        {
            // De Morgan on complete claims. Every static member gets its
            // own ordinal, including in its definedness and coverage tests.
            let mut disjunction = String::from("(or");
            for i in span.clone() {
                disjunction.push_str(&format!(" (not claim{i})"));
            }
            disjunction.push(')');
            disjunction
        } else {
            let test = selector(index, groups);
            if shared && group.is_some() {
                // Every member is already protected by the same premises.
                format!("(not (=> premises {test}))")
            } else {
                format!("(not {test})")
            }
        };
        input.push_str(&format!("(push 1)\n(assert {failure})\n{check}\n(pop 1)\n"));
    }
    input
}

// A SAT result needs a typed witness. Recover the exact word sorts from
// our own line-oriented declarations, without inspecting any SMT term.
fn word_sizes<'a>(program: &str, names: &'a [String]) -> Result<BTreeMap<&'a str, usize>, String> {
    let mut sizes: BTreeMap<_, _> = names.iter().map(|name| (name.as_str(), 0)).collect();
    for line in program.lines() {
        let header = if let Some(decl) = line.strip_prefix("(declare-const ") {
            decl.split_once(' ')
        } else {
            line.strip_prefix("(define-fun ")
                .and_then(|decl| decl.split_once(" () "))
        };
        let Some((key, sort)) = header else { continue };
        let Some(size) = sizes.get_mut(key) else {
            continue;
        };
        if *size != 0 {
            return Err("duplicate model declaration".into());
        }
        *size = if sort.starts_with("(_ BitVec 32)") {
            32
        } else if sort.starts_with("(_ BitVec 64)") {
            64
        } else if sort == "Bool)" || sort.starts_with("Bool ") {
            1
        } else {
            return Err("expected unsigned model word".into());
        };
    }
    if sizes.len() != names.len() || sizes.values().any(|size| *size == 0) {
        return Err("missing or duplicate model declaration".into());
    }
    Ok(sizes)
}

fn model(program: &str, names: &[String], out: &str, entry: bool) -> Result<Values, String> {
    let mut rest = out.trim();
    for _ in 0..=usize::from(entry) {
        let (status, tail) = rest
            .split_once(char::is_whitespace)
            .ok_or("missing witness")?;
        if status != "sat" {
            return Err("cannot replay solver model".into());
        }
        rest = tail.trim_start();
    }
    let mut sizes = word_sizes(program, names)?;
    let mut pairs = rest
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .ok_or("malformed witness list")?
        .trim();
    let mut values = Values::new();
    while !pairs.is_empty() {
        let (pair, tail) = pairs
            .strip_prefix('(')
            .and_then(|s| s.split_once(')'))
            .ok_or("malformed witness pair")?;
        let mut fields = pair.split_ascii_whitespace();
        let key = fields.next().ok_or("missing witness name")?;
        let width = sizes.remove(key).ok_or("extra or duplicate model item")?;
        let token = fields.next().ok_or("missing witness value")?;
        if fields.next().is_some() {
            return Err("unexpected extra witness field".into());
        }
        let value = if width == 1 {
            match token {
                "false" => 0,
                "true" => 1,
                _ => return Err("expected boolean witness".into()),
            }
        } else {
            let hex = token.strip_prefix("#x").ok_or("invalid witness")?;
            if hex.len() != width / 4 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("incorrectly sized or malformed model word".into());
            }
            u64::from_str_radix(hex, 16).map_err(|_| "invalid model word")?
        };
        values.insert(key.to_owned(), value);
        pairs = tail.trim_start();
    }
    if !sizes.is_empty() {
        return Err("incomplete solver model".into());
    }
    Ok(values)
}

fn symbolic_member(names: &[String], index: usize) -> bool {
    names.iter().any(|key| key == "ordinal") && names.contains(&format!("member{index}"))
}

// No unsafe FFI in the Rust compiler. A standalone z3 executable is sufficient.
// On machines with only libz3, the same small C API adapter as in aidc.py runs
// in isolated Python. It receives SMT-LIB, not AID source.
fn bridge(
    program: &str,
    indices: Range<usize>,
    names: &[String],
    groups: Option<&Groups>,
) -> Scheduled {
    let first = indices.start;
    let result = bridge_once(program, indices, names, groups)?;
    if let Some(Hit::Member(claim, words)) = &result
        && (groups.is_some() || *claim != first)
        && symbolic_member(names, *claim)
    {
        // As with the executable solver, ask for a symbolic member in
        // isolation. Do this only after locating an individual SAT claim.
        let claim = *claim;
        if words.get("coverage") != Some(&1)
            || !matches!(words.get(&format!("d{claim}")), Some(0 | 1))
            || !matches!(words.get(&format!("member{claim}")), Some(0 | 1))
        {
            return Err("invalid initial symbolic witness".into());
        }
        return match bridge_once(program, claim..claim + 1, names, None) {
            Ok(Some(Hit::Member(i, values))) if i == claim => Ok(Some(Hit::Member(i, values))),
            Err(Failure::Unknown { index, reason }) => Err(Failure::WitnessUnknown {
                claim,
                index,
                reason,
            }),
            Err(err @ Failure::Error(_)) => Err(err),
            _ => Err("symbolic violation not confirmed".into()),
        };
    }
    Ok(result)
}

fn bridge_once(
    program: &str,
    indices: Range<usize>,
    names: &[String],
    groups: Option<&Groups>,
) -> Scheduled {
    let task = if let Some(g) = groups {
        format!("group {} {} {}", g.size, g.leading, g.count)
    } else if indices.start == 0 {
        indices.end.to_string()
    } else if indices.len() > 1 {
        format!("span {} {}", indices.start, indices.end)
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
    if let Some(position) = out.trim().strip_prefix("group ") {
        let part = position
            .parse::<usize>()
            .ok()
            .and_then(|i| groups?.spans.get(i))
            .filter(|range| range.len() > 1)
            .ok_or("invalid failed group from the embedded adapter")?;
        return Ok(Some(Hit::Group(part.clone())));
    }
    let response = bridge_answer(program, indices, names, &out)?;
    if let Some((index, words)) = response {
        let member = match groups {
            None => index,
            Some(plan) if plan.spans[index].len() == 1 => plan.spans[index].start,
            Some(_) => return Err("unexpected model for a composite group".into()),
        };
        return Ok(Some(Hit::Member(member, words)));
    }
    Ok(None)
}

fn bridge_answer(
    program: &str,
    indices: std::ops::Range<usize>,
    names: &[String],
    out: &str,
) -> Answer {
    if out.trim() == "unsat" {
        return Ok(None);
    }
    if out.trim() == "infeasible" {
        return Err(Failure::Infeasible);
    }
    if let Some(detail) = out.trim().strip_prefix("unknown ") {
        let (position, reason) = detail.split_once(' ').unwrap_or((detail, ""));
        let index = if position == "entry" && program.contains("(check-sat") {
            None
        } else {
            let id = position
                .parse::<usize>()
                .ok()
                .filter(|n| indices.contains(n))
                .ok_or("invalid inconclusive claim")?;
            Some(id)
        };
        if reason.len() > 256 || !reason.bytes().all(|b| (32..=126).contains(&b)) {
            return Err("invalid unknown reason".into());
        }
        return Err(Failure::Unknown {
            index,
            reason: (!reason.is_empty()).then(|| reason.to_owned()),
        });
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
    let mut sizes = word_sizes(program, names)?;
    let mut values = Values::new();
    for item in fields {
        let (name, value) = item.split_once('=').ok_or("invalid model item")?;
        let width = sizes.remove(name).ok_or("extra or duplicate model item")?;
        if !value.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid decimal witness".into());
        }
        let word: u64 = value.parse().map_err(|_| "invalid value")?;
        if width < 64 && word >= (1u64 << width) {
            return Err("model value exceeds word width".into());
        }
        values.insert(name.to_owned(), word);
    }
    if !sizes.is_empty() {
        return Err("incomplete solver model".into());
    }
    Ok(Some((id, values)))
}

pub fn solve(program: &str, count: usize, names: &[String]) -> Answer {
    diagnose(program, 0..count, names)
}

pub fn solve_grouped(program: &str, names: &[String], groups: &Groups) -> Scheduled {
    check(program, 0..groups.spans.len(), names, Some(groups))
}

pub fn diagnose(program: &str, span: Range<usize>, names: &[String]) -> Answer {
    match check(program, span, names, None)? {
        None => Ok(None),
        Some(Hit::Member(index, values)) => Ok(Some((index, values))),
        Some(Hit::Group(_)) => Err("unexpected group for an individual check".into()),
    }
}

/// Search for a shorter witness only after an actual rejection.
pub fn replay_claim(program: &str, index: usize, names: &[String]) -> Answer {
    diagnose(program, index..index + 1, names)
}

fn check(
    program: &str,
    indices: Range<usize>,
    names: &[String],
    groups: Option<&Groups>,
) -> Scheduled {
    if indices.is_empty() {
        return Err("missing proof obligations".into());
    }
    if names.is_empty()
        || names.iter().any(|key| {
            !key.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
                || !key
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        })
        || names.iter().collect::<BTreeSet<_>>().len() != names.len()
    {
        return Err("invalid model fields".into());
    }
    let args = ["-in", "-smt2"];
    let result = match invoke("z3", &args, &queries_for(program, indices.clone(), groups)) {
        // A non-directory component of PATH may make execvp return ENOTDIR
        // when there is no executable. A solver that ran and failed must
        // still fail the build.
        Err(e)
            if matches!(
                e.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) =>
        {
            return bridge(program, indices, names, groups);
        }
        Err(e) => return Err(format!("Z3 failed: {e}").into()),
        Ok(answer) => answer,
    };
    let mut replies = result.split_whitespace();
    let entry = program.contains("(check-sat");
    if entry {
        match replies.next() {
            Some("sat") => {}
            Some("unsat") => return Err(Failure::Infeasible),
            Some("unknown") => {
                return Err(Failure::Unknown {
                    index: None,
                    reason: None,
                });
            }
            _ => return Err("inconclusive entry feasibility check".into()),
        }
    }
    let results: Vec<_> = replies.collect();
    // The native batch interface reports statuses only. Never rerun a
    // timed-out claim to guess the original reason. An incomplete batch
    // can still identify its first inconclusive obligation.
    if let Some(n) = results.iter().position(|&s| s != "unsat")
        && n < indices.len()
        && results[n] == "unknown"
    {
        return Err(Failure::Unknown {
            index: Some(indices.start + n),
            reason: None,
        });
    }
    if results.len() != indices.len() {
        return Err("unexpected solver output".into());
    }
    for (index, status) in indices.zip(results) {
        match status {
            "unsat" => continue,
            "sat" => {}
            _ => return Err(format!("inconclusive postcondition check: {status}").into()),
        }
        if let Some(plan) = groups
            && plan.spans[index].len() > 1
        {
            return Ok(Some(Hit::Group(plan.spans[index].clone())));
        }
        let member = groups.map_or(index, |g| g.spans[index].start);
        // The native model request already has a fresh solver. A singleton
        // at the tail of a group must use the standalone command as well.
        let check = if symbolic_member(names, member) {
            check_command(program)
        } else {
            plan_command(program, groups)
        };
        let term = selector(index, groups);
        let query = format!(
            "{program}(assert (not {term}))\n{check}\n(get-value ({}))\n",
            names.join(" ")
        );
        let out = invoke("z3", &args, &query).map_err(|e| format!("model unavailable: {e}"))?;
        return Ok(Some(Hit::Member(
            member,
            model(program, names, &out, entry)?,
        )));
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_checks_preserve_opcode_width_and_operand_order() {
        let a = "(define-fun A () (_ BitVec 64) (bvsrem x y))\n";
        for (next, same) in [
            ("(define-fun B () (_ BitVec 64) (bvsrem x y))\n", true),
            ("(define-fun B () (_ BitVec 32) (bvsrem x y))\n", false),
            ("(define-fun B () (_ BitVec 64) (bvsrem y x))\n", false),
            ("(define-fun B () (_ BitVec 64) (bvsdiv x y))\n", false),
            ("(define-fun B () (_ BitVec 64) (bvurem x y))\n", false),
        ] {
            let script = format!("{a}{next}");
            assert_eq!(repeated_signed_division(&script), same);
            assert_eq!(check_command(&script) == DIVISION_CHECK, same);
        }
    }

    #[test]
    fn a_comment_never_makes_an_independent_claim_vacuous() {
        let src = "(set-logic QF_BV)\n(set-option :timeout 5000)\n; aid: scoped premises\n(define-fun premises () Bool false)\n(declare-const x (_ BitVec 32))\n(define-fun claim0 () Bool (=> premises false))\n";
        let partial = format!("{src}(define-fun claim1 () Bool false)\n");
        let all = format!("{src}(define-fun claim1 () Bool (=> premises false))\n");
        let indented = format!("{src}   (define-fun claim1 () Bool false)\n");
        assert!(!shared_premises(&partial, 2));
        assert!(!shared_premises(&indented, 2));
        assert!(shared_premises(&all, 2));
        let plan = Groups::new(2, 0, 8).unwrap().unwrap();
        let select = queries_for(&all, 0..1, Some(&plan));
        assert!(select.contains("(not (=> premises (and claim0 claim1)))"));
        let names = ["x".to_string()];
        assert!(solve_grouped(&all, &names, &plan).unwrap().is_none());
        assert!(matches!(
            solve_grouped(&indented, &names, &plan).unwrap(),
            Some(Hit::Group(_))
        ));
        assert!(matches!(
            solve_grouped(&partial, &names, &plan).unwrap(),
            Some(Hit::Group(_))
        ));
    }

    const QUERY: &str =
        "(declare-const x (_ BitVec 64))\n(define-fun y () (_ BitVec 32) #x00000001)\n";

    #[test]
    fn groups_cover_the_exact_sequence_once_and_preserve_calls() {
        for size in 1..=8 {
            for count in 1..=32 {
                for leading in 0..=count {
                    if let Some(plan) = Groups::new(count, leading, size).unwrap() {
                        assert_eq!(
                            plan.spans.iter().cloned().flatten().collect::<Vec<_>>(),
                            (0..count).collect::<Vec<_>>()
                        );
                        assert!(
                            plan.spans
                                .iter()
                                .all(|r| r.len() <= size && (r.start >= leading || r.len() == 1))
                        );
                    } else {
                        assert!(size == 1 || count - leading < 2);
                    }
                }
            }
        }
        for (total, calls, size) in [(0, 0, 1), (3, 4, 8), (2, 0, 0), (2, 0, 9)] {
            assert!(Groups::new(total, calls, size).is_err());
        }
        let plan = Groups::new(12, 1, 8).unwrap().unwrap();
        assert_eq!(selector(0, Some(&plan)), "claim0");
        assert_eq!(selector(2, Some(&plan)), "(and claim9 claim10 claim11)");
    }

    #[test]
    fn dense_claims_and_group_width_select_a_fixed_plan() {
        // Cost-filter examples only. Do not send these syntactic shapes to Z3.
        let shape = |tag: &str, count: usize, selects: usize, arms: usize| {
            let mut s = format!("(set-logic QF_BV)\n{tag}");
            s.push_str(&format!(
                "(define-fun data () Bool {})\n",
                "(ite p x y) ".repeat(arms)
            ));
            s.push_str(&"(define-fun v () Bool (ite p x y))\n".repeat(selects - arms));
            for i in 0..count {
                s.push_str(&format!("(define-fun claim{i} () Bool true)\n"));
            }
            s
        };
        let scalar = "; aid: scalar joins\n";
        let event = "; aid: event order\n";
        let eight = Groups::new(8, 0, 8).unwrap();
        let short = Groups::new(8, 3, 8).unwrap();
        assert_ne!(check_command(&shape(scalar, 8, 511, 8)), FLAT_CHECK);
        assert_ne!(check_command(&shape(scalar, 7, 512, 8)), FLAT_CHECK);
        assert_eq!(check_command(&shape(scalar, 8, 512, 8)), FLAT_CHECK);
        assert_eq!(plan_command(&shape("", 8, 512, 8), None), "(check-sat)");
        assert_eq!(
            plan_command(&shape("", 8, 512, 8), eight.as_ref()),
            SPLIT_CHECK
        );
        assert_eq!(
            plan_command(&shape(event, 8, 64, 8), short.as_ref()),
            BOUNDED_CONTEXT
        );
        assert_eq!(
            plan_command(&shape(event, 8, 64, 7), eight.as_ref()),
            BOUNDED_CONTEXT
        );
        assert_eq!(
            plan_command(&shape(event, 8, 64, 8), eight.as_ref()),
            SPLIT_CHECK
        );
        let many = Groups::new(17, 0, 8).unwrap();
        assert_eq!(
            plan_command(&shape("", 17, 543, 8), many.as_ref()),
            "(check-sat)"
        );
        assert_eq!(
            plan_command(&shape("", 17, 544, 8), many.as_ref()),
            SPLIT_CHECK
        );
    }

    #[test]
    fn select_product_strategy_before_solving_and_keep_join_priority() {
        let product = "; aid: symbolic product\n";
        assert_eq!(queries(product, 2).matches(PRODUCT_CHECK).count(), 2);
        for marker in ["; aid: scalar joins\n", "; aid: event order\n"] {
            assert_eq!(
                check_command(&format!("{marker}{product}")),
                check_command(marker)
            );
        }
        assert_eq!(check_command(QUERY), "(check-sat)");
    }

    #[test]
    fn product_strategy_follows_only_exact_aliases() {
        let base = "(define-fun t1 () (_ BitVec 32) (bvsub (_ bv8 32) k))\n";
        let product = "(define-fun y () (_ BitVec 32) (bvmul t3 t3))\n";
        for (rhs, want) in [("t1", true), ("t10", false), ("(bvadd t1 k)", false)] {
            let text = format!(
                "{base}(define-fun t2 () (_ BitVec 32) {rhs})\n(define-fun t3 () (_ BitVec 32) t2)\n{product}"
            );
            assert_eq!(multiplies_difference(&text), want);
        }
    }

    #[test]
    fn dense_order_bounds_preprocessing_only() {
        let marker = "; aid: event order\n";
        let choice = "(ite a b c)\n";
        let below = format!("{marker}{}", choice.repeat(63));
        assert_eq!(check_command(&below), check_command(marker));
        let at = below + choice;
        assert_eq!(check_command(&at), BOUNDED_CONTEXT);
        assert_eq!(check_command(&choice.repeat(64)), "(check-sat)");
    }

    #[test]
    fn contextual_cost_counts_repeated_references_without_expanding_the_term() {
        let mut term = String::from("(define-fun a0 () Bool (ite true false true))\n");
        for i in 0..10 {
            term.push_str(&format!("(define-fun a{} () Bool (or a{i} a{i}))\n", i + 1));
        }
        let over = format!("{term}(define-fun a11 () Bool (and a0 a10))\n");
        for marker in ["; aid: scalar joins\n", "; aid: event order\n"] {
            assert_eq!(
                check_command(&format!("{marker}{term}")),
                check_command(marker)
            );
            let program = format!("{marker}{over}");
            assert_eq!(check_command(&program), BOUNDED_CONTEXT);
            assert_eq!(queries(&program, 3).matches(BOUNDED_CONTEXT).count(), 3);
        }
        assert_eq!(check_command(&over), "(check-sat)");
    }

    #[test]
    fn contextual_cost_counts_or_without_requiring_any_nested_ite() {
        let mut term = String::from("(define-fun a0 () Bool true)\n");
        for i in 0..10 {
            term.push_str(&format!("(define-fun a{} () Bool (or a{i} a{i}))\n", i + 1));
        }
        term.push_str("(define-fun b () Bool (or a10 true))\n");
        assert!(!large_context(&term)); // Exactly 1024 inlined joins.
        term.push_str("(define-fun c () Bool (or false b))\n");
        assert!(large_context(&term));
        assert!(!large_context(&term.replace("(or ", "(bvor ")));
        assert_eq!(check_command(&term), "(check-sat)");
        for marker in ["; aid: scalar joins\n", "; aid: event order\n"] {
            let program = format!("{marker}{term}");
            assert_eq!(check_command(&program), BOUNDED_CONTEXT);
            assert_eq!(queries(&program, 3).matches(BOUNDED_CONTEXT).count(), 3);
        }
    }

    #[test]
    fn product_predicates_with_shared_or_independent_joins() {
        let marker = "; aid: scalar joins\n";
        let product = "(define-fun p () (_ BitVec 32) (bvmul x x))\n";
        let mut query = format!("{marker}{product}");
        for n in 0..32 {
            assert_ne!(check_command(&query), PRODUCT_JOINS);
            query.push_str(&format!("(define-fun v{n} () Bool (or a b))\n"));
        }
        assert_eq!(check_command(&query), PRODUCT_JOINS);
        assert_eq!(queries(&query, 3).matches(PRODUCT_JOINS).count(), 3);
        for alt in [
            query.replace(product, ""),
            query.replace(marker, ""),
            format!("{query}; aid: symbolic product\n"),
            format!("{query}; aid: indexed history\n"),
        ] {
            assert_ne!(check_command(&alt), PRODUCT_JOINS);
        }
        let mut nested = format!("{marker}{product}(define-fun b0 () Bool (or a b))\n");
        for n in 0..11 {
            nested.push_str(&format!("(define-fun b{} () Bool (or b{n} b{n}))\n", n + 1));
        }
        assert_eq!(check_command(&nested), PRODUCT_JOINS);
    }

    #[test]
    fn indexed_history_uses_the_bitvector_tactic_without_overriding_products() {
        let history = "; aid: indexed history\n";
        assert_eq!(check_command(history), "(check-sat-using qfbv)");
        assert_eq!(
            check_command(&format!("{history}; aid: symbolic product\n")),
            PRODUCT_CHECK
        );
        assert_eq!(
            check_command(&format!("{history}; aid: event order\n")),
            "(check-sat-using qfbv)"
        );
    }

    #[test]
    fn dependency_depth_does_not_count_parallel_products_or_repeated_operands() {
        let mut serial = String::new();
        let mut parallel = String::new();
        for i in 0..16 {
            assert_eq!(check_command(&serial), "(check-sat)");
            let term = format!(
                "(define-fun y{} () (_ BitVec 64) (bvmul y{i} y{i}))\n",
                i + 1
            );
            serial.push_str(&term);
            parallel.push_str(&term.replace(&format!("y{i} y{i}"), "y0 y0"));
        }
        assert_eq!(check_command(&serial), CHAIN_CHECK);
        assert_eq!(check_command(&parallel), "(check-sat)");
        assert_eq!(
            check_command(&format!("{serial}; aid: symbolic product\n")),
            PRODUCT_CHECK
        );
        assert_eq!(
            check_command(&format!("{serial}; aid: scalar joins\n")),
            check_command("; aid: scalar joins\n")
        );
    }

    #[test]
    fn native_model_has_exact_word_sizes_and_structure() {
        let names = ["x".to_owned(), "y".to_owned()];
        let reply = "sat\nsat\n((y #x00000001)\n (x #xffffffffffffffff))\n";
        let result = model(QUERY, &names, reply, true).unwrap();
        assert_eq!((result["x"], result["y"]), (u64::MAX, 1));
        assert!(model(QUERY, &names, reply, false).is_err());
        for bad in [
            reply.replace("sat\nsat", "sat\nunknown"),
            reply.replace("00000001", "0000000000000001"),
            reply.replace("ffffffffffffffff", "ffffffff"),
            reply.replace("ffffffffffffffff", "+000000000000001"),
            reply.replace("(x", "(y"),
            reply.replace("))", ")"),
            reply.replace("((", "("),
            reply.replace(")\n (", " "),
            format!("{reply}junk"),
        ] {
            assert!(model(QUERY, &names, &bad, true).is_err(), "{bad}");
        }
        assert!(model(&QUERY.repeat(2), &names, reply, true).is_err());
    }

    #[test]
    fn adapter_keeps_the_unknown_claim_and_rejects_an_unrelated_index() {
        let names = ["x".to_owned(), "y".to_owned()];
        assert!(matches!(
            bridge_answer(QUERY, 5..6, &names, "unknown 5 canceled"),
            Err(Failure::Unknown { index: Some(5), reason: Some(why) }) if why == "canceled"
        ));
        for invalid in [
            "unknown entry timeout",
            "unknown 4 timeout",
            "unknown 5 timeout\nunsat",
        ] {
            assert!(matches!(
                bridge_answer(QUERY, 5..6, &names, invalid),
                Err(Failure::Error(_))
            ));
        }
    }

    #[test]
    fn bool_witness_keeps_its_sort_and_bridge_width() {
        let query = "(declare-const x Bool)\n(define-fun ret () Bool (not x))\n";
        let fields = ["x".to_owned(), "ret".to_owned()];
        let good = "sat\n((x true) (ret false))";
        let values = model(query, &fields, good, false).unwrap();
        assert_eq!((values["x"], values["ret"]), (1, 0));
        for bad in ["#x00000001", "True", "true false", "truex", "0", ""] {
            assert!(model(query, &fields, &good.replace("true", bad), false).is_err());
        }
        assert!(model(QUERY, &fields, good, false).is_err());
        let bridge = |reply| bridge_answer(query, 0..1, &fields, reply);
        assert_eq!(bridge("sat 0 ret=0 x=1").unwrap().unwrap().1, values);
        assert!(bridge("sat 0 ret=2 x=1").is_err());
    }

    #[test]
    fn embedded_adapter_cannot_relabel_or_truncate_a_failure() {
        let names = ["x".to_owned(), "y".to_owned()];
        let check = |text| bridge_answer(QUERY, 2..3, &names, text);
        let (index, result) = check("sat 2 x=18446744073709551615 y=4294967295")
            .unwrap()
            .unwrap();
        assert_eq!(
            (index, result["x"], result["y"]),
            (2, u64::MAX, u64::from(u32::MAX))
        );
        for bad in [
            "sat 1 x=1 y=0",
            "sat 2 x=1 y=4294967296",
            "sat 2 x=18446744073709551616 y=1",
            "sat 2 x=1 y=+1",
            "sat 2 x=1 x=1 y=0",
            "sat 2 x=1",
            "unknown",
            "unsat sat",
        ] {
            assert!(check(bad).is_err(), "{bad}");
        }
    }
}
