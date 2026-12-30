//! Closed token linkage. The linker resolves item paths without opening files,
//! visiting the process environment or exposing internal names to other scopes.
use crate::lexer::{Lexer, Token};
use crate::{Diagnostic, Result};
use std::collections::{BTreeMap, BTreeSet};

pub struct Word {
    pub text: String,
    pub line: usize,
    pub column: usize,
}

pub struct Package {
    pub words: Vec<Word>,
    origins: BTreeMap<(usize, usize), usize>,
    pub names: BTreeMap<String, String>,
}

impl Package {
    fn push(&mut self, t: Token<'_>, text: &str) {
        self.words.push(Word {
            text: text.into(),
            line: t.line,
            column: t.column,
        });
        if t.text != text {
            self.origins.insert((t.line, t.column), t.end_column());
        }
    }
    pub fn locate(&self, err: &mut Diagnostic) {
        let display = |text: &str| {
            let mut out = String::new();
            for part in text.split_inclusive(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
                let word = part.trim_end_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_');
                out.push_str(self.names.get(word).map_or(word, String::as_str));
                out.push_str(&part[word.len()..]);
            }
            out
        };
        err.message = display(&err.message);
        if let Some(proof) = &mut err.proof {
            proof.procedure = display(&proof.procedure);
            if let Some(callee) = &mut proof.callee {
                *callee = display(callee);
            }
        }
        if let Some(model) = &mut err.counterexample
            && let Some(call) = &mut model.call
        {
            call.callee = display(&call.callee);
        }
        if let Some(&end) = self.origins.get(&(err.line, err.column)) {
            err.end_column = end;
        }
        for note in &mut err.notes {
            note.message = display(&note.message);
            if let Some(&end) = self.origins.get(&(note.line, note.column)) {
                note.end_column = end;
            }
        }
    }
}

fn reserved(text: &str) -> bool {
    crate::parser::reserved(text)
        || matches!(
            text,
            "module"
                | "pub"
                | "use"
                | "as"
                | "fn"
                | "when"
                | "in"
                | "is"
                | "val"
                | "class"
                | "ordered"
                | "requires"
                | "ensures"
                | "for"
                | "limit"
                | "mut"
                | "own"
                | "loan"
                | "edit"
                | "move"
                | "finish"
                | "consume"
                | "retain"
                | "raw"
                | "code"
                | "layout"
                | "at"
                | "size"
                | "align"
                | "published"
                | "cancelled"
                | "consumed"
                | "retained"
        )
}

fn ident(t: Token<'_>) -> Result<&str> {
    if (!t.text.as_bytes()[0].is_ascii_alphabetic() && !t.text.starts_with('_')) || reserved(t.text)
    {
        return Err(t.error("E84", "expected a module identifier"));
    }
    Ok(t.text)
}

fn encode(path: &[&str]) -> String {
    "aidm_".to_owned()
        + &path
            .iter()
            .map(|s| format!("{}_{s}", s.len()))
            .collect::<Vec<_>>()
            .join("_")
}

fn path<'s>(tokens: &[Token<'s>], mut i: usize) -> Result<(Vec<&'s str>, usize)> {
    let mut words = vec![ident(tokens[i])?];
    i += 1;
    while tokens.get(i).is_some_and(|t| t.text == "::") {
        let t = tokens
            .get(i + 1)
            .ok_or_else(|| tokens[i].error("E84", "missing name after ::"))?;
        words.push(ident(*t)?);
        i += 2;
    }
    Ok((words, i))
}

struct Item<'s> {
    kind: &'s str,
    scope: Vec<&'s str>,
    public: bool,
    name: Token<'s>,
    link: String,
    start: usize,
    end: usize,
    definition: usize,
}

fn item_end(tokens: &[Token<'_>], start: usize) -> Result<usize> {
    let mut stack = Vec::new();
    let mut expression = false;
    let kind = tokens[start].text;
    for (i, t) in tokens.iter().enumerate().skip(start) {
        match t.text {
            "(" => stack.push(")"),
            "[" => stack.push("]"),
            "{" => stack.push("}"),
            ")" | "]" | "}" => {
                if stack.pop() != Some(t.text) {
                    return Err(t.error("E84", "unbalanced module item"));
                }
                if stack.is_empty() && t.text == "}" && !expression {
                    return Ok(i + 1);
                }
            }
            "=" if stack.is_empty() && kind == "fn" => expression = true,
            ";" if stack.is_empty() && (!matches!(kind, "fn" | "proc") || expression) => {
                return Ok(i + 1);
            }
            _ => {}
        }
    }
    Err(tokens[start].error("E84", "unterminated module item"))
}

struct Import<'s> {
    owner: Vec<&'s str>,
    at: Token<'s>,
    path: Vec<&'s str>,
    alias: Token<'s>,
}

#[derive(Default)]
struct Index<'s> {
    declarations: BTreeMap<Vec<&'s str>, usize>,
    aliases: BTreeMap<Vec<&'s str>, usize>,
    precisions: BTreeMap<Vec<&'s str>, &'static str>,
    items: Vec<Item<'s>>,
}

impl<'s> Index<'s> {
    fn resolve(&self, owner: &[&str], path: &[&str], at: Token<'s>) -> Result<usize> {
        let id = *self
            .declarations
            .get(path)
            .ok_or_else(|| at.error("E85", format!("unknown module item {}", path.join("::"))))?;
        let def = &self.items[id];
        if owner != def.scope && !def.public {
            return Err(at
                .error("E86", format!("{} is private", path.join("::")))
                .note(def.name, "declared here"));
        }
        Ok(id)
    }

    fn collect(tokens: &[Token<'s>]) -> Result<Self> {
        let mut index = Self::default();
        let mut scopes = BTreeMap::new();
        let mut here = Vec::new();
        let mut uses = Vec::new();
        let mut root = false;
        let mut i = 0;
        while i < tokens.len() - 1 {
            let at = tokens[i];
            if at.text == "module" {
                if root || !here.is_empty() {
                    return Err(
                        at.error("E84", "declare modules first and use :: for nested paths")
                    );
                }
                let (name, j) = path(tokens, i + 1)?;
                if tokens[j].text != "{" {
                    return Err(tokens[j].error("E84", "expected a module block"));
                }
                if let Some(prev) = scopes.insert(name.clone(), at) {
                    return Err(at
                        .error("E84", "duplicate module")
                        .note(prev, "first declaration"));
                }
                here = name;
                i = j + 1;
                continue;
            }
            if at.text == "}" && !here.is_empty() {
                here.clear();
                i += 1;
                continue;
            }
            root |= here.is_empty();
            if at.text == "use" {
                let (target, mut end) = path(tokens, i + 1)?;
                if target.len() < 2
                    && !(tokens[end].text == "as"
                        && crate::numeric::floating(crate::numeric::builtin(target[0])))
                {
                    return Err(at.error("E85", "use expects a qualified item"));
                }
                let mut alias = tokens[end - 1];
                if tokens[end].text == "as" {
                    alias = tokens[end + 1];
                    ident(alias)?;
                    end += 2;
                }
                if tokens[end].text != ";" {
                    return Err(tokens[end].error("E84", "expected ; after use"));
                }
                uses.push(Import {
                    owner: here.clone(),
                    at: tokens[i + 1],
                    path: target,
                    alias,
                });
                i = end + 1;
                continue;
            }
            let public = here.is_empty() || at.text == "pub";
            if at.text == "pub" {
                i += 1;
            }
            let start = i;
            let effectful = tokens[i].text == "internal";
            if effectful {
                i += 1;
                if tokens[i].text != "proc" {
                    return Err(tokens[i].error("E84", "expected proc after internal"));
                }
            }
            let kind = tokens[i].text;
            if !matches!(
                kind,
                "fn" | "proc"
                    | "record"
                    | "struct"
                    | "workspace"
                    | "wire"
                    | "value"
                    | "const"
                    | "enum"
                    | "address"
                    | "error"
            ) {
                return Err(tokens[i].error("E84", "expected a declaration in module"));
            }
            if kind == "proc" && !public && !effectful {
                return Err(tokens[i].error("E86", "module entry points need pub proc"));
            }
            let definition = i + 1 + usize::from(kind == "value");
            let name = *tokens
                .get(definition)
                .ok_or_else(|| tokens[i].error("E84", "missing declaration name"))?;
            if kind == "value" && tokens[i + 1].text != "class" {
                return Err(tokens[i + 1].error("E84", "expected value class"));
            }
            if !here.is_empty() {
                ident(name)?;
            }
            let mut qualified = here.clone();
            qualified.push(name.text);
            let link = if here.is_empty() {
                name.text.to_owned()
            } else {
                encode(&qualified)
            };
            let end = item_end(tokens, i)?;
            if let Some(old) = index.declarations.insert(qualified, index.items.len()) {
                return Err(name
                    .error("E87", "duplicate name in namespace")
                    .note(index.items[old].name, "first declaration"));
            }
            index.items.push(Item {
                kind: if effectful { "fn" } else { kind },
                scope: here.clone(),
                public,
                name,
                link,
                start,
                end,
                definition,
            });
            i = end;
        }
        if !here.is_empty() {
            return Err(tokens[tokens.len() - 1].error("E84", "missing } after module"));
        }
        let imports: BTreeSet<_> = uses
            .iter()
            .map(|u| {
                let mut dest = u.owner.clone();
                dest.push(u.alias.text);
                dest
            })
            .collect();
        for dep in uses {
            let target = if dep.path.len() == 1 {
                None
            } else {
                Some(index.resolve(&dep.owner, &dep.path, dep.at)?)
            };
            let mut key = dep.owner;
            key.push(dep.alias.text);
            if index.declarations.contains_key(&key)
                || index.aliases.contains_key(&key)
                || index.precisions.contains_key(&key)
            {
                return Err(dep.alias.error("E87", "conflicting import"));
            }
            if let Some(target) = target {
                index.aliases.insert(key, target);
            } else {
                let precision = match dep.path[0] {
                    "f32" | "float" => "f32",
                    "f64" | "double" => "f64",
                    _ => unreachable!("checked precision import"),
                };
                let alias = dep.alias.text;
                if crate::numeric::builtin(alias).is_some()
                    || crate::real::unary(alias)
                    || crate::casts::predicate(alias).is_some()
                    || matches!(
                        alias,
                        "fp" | "fit"
                            | "old"
                            | "result"
                            | "all"
                            | "reads"
                            | "observed"
                            | "before"
                            | "unwritten"
                    )
                    || index.declarations.contains_key(&vec![precision])
                    || [dep.path[0], precision].iter().any(|&word| {
                        let mut local = key.clone();
                        *local.last_mut().unwrap() = word;
                        index.declarations.contains_key(&local) || imports.contains(&local)
                    })
                {
                    return Err(dep.alias.error("E87", "conflicting floating type alias"));
                }
                index.precisions.insert(key, precision);
            }
        }
        Ok(index)
    }

    fn emit(&self, tokens: &[Token<'s>], item: &Item<'s>, out: &mut Package) -> Result<()> {
        let mut code = false;
        let mut brackets = 0i32;
        let mut locals = BTreeSet::new();
        let mut i = item.start;
        let body = &tokens[..item.end];
        while i < item.end {
            let mut at = body[i];
            let word = at.text;
            let prev = if i == item.start {
                ""
            } else {
                body[i - 1].text
            };
            let next = body.get(i + 1).map(|t| t.text).unwrap_or("");
            brackets += i32::from(word == "[") - i32::from(word == "]");
            if brackets == 0 && (word == "{" || (word == "=" && item.kind == "fn")) {
                code = true;
            }
            if i < item.definition
                || prev == "."
                || (!code
                    && i > item.definition
                    && matches!(item.kind, "fn" | "proc")
                    && ((matches!(word, "reads" | "observed" | "before" | "unwritten")
                        && next == "(")
                        || (word == "all"
                            && next != "is"
                            && next.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                            && body.get(i + 2).is_some_and(|t| t.text == "in"))))
                || (matches!(
                    item.kind,
                    "record" | "struct" | "workspace" | "wire" | "value"
                ) && next == ":")
                || (matches!(item.kind, "enum" | "error") && next == "=")
                || (matches!(prev, "(" | ",") && next == "=")
            {
                out.push(at, word);
                i += 1;
                continue;
            }
            let target = if next == "::" {
                let (words, end) = path(body, i)?;
                let target = self.resolve(&item.scope, &words, at)?;
                i = end;
                at = body[i - 1];
                target
            } else {
                let mut key = item.scope.clone();
                key.push(word);
                if let Some(&ty) = self.precisions.get(&key) {
                    let type_use = prev == ":"
                        || (prev == "->" && !code && brackets == 0)
                        || (prev == "<"
                            && i >= item.start + 2
                            && matches!(body[i - 2].text, "view" | "buffer"));
                    if !type_use && next != "(" {
                        return Err(at.error("E87", "expected a floating type or conversion"));
                    }
                    out.push(at, ty);
                    i += 1;
                    continue;
                }
                let found = self
                    .declarations
                    .get(&key)
                    .or_else(|| self.aliases.get(&key));
                if !code && prev == "all" && next == "in" && found.is_some() {
                    return Err(at.error("E87", "binding shadows an item or import"));
                }
                if (next == ":"
                    || matches!(prev, "let" | "mut" | "val" | "for" | "as")
                    || (prev == "finish" && next == "="))
                    && i != item.definition
                {
                    if found.is_some() && !reserved(word) {
                        return Err(at.error("E87", "binding shadows an item or import"));
                    }
                    locals.insert(word);
                }
                i += 1;
                if found.is_none()
                    && !item.scope.is_empty()
                    && self.declarations.contains_key(&vec![word])
                    && !locals.contains(word)
                    && !reserved(word)
                {
                    return Err(
                        at.error("E86", "root declarations are not visible inside a module")
                    );
                }
                if !reserved(word)
                    && let Some(&id) = found
                {
                    id
                } else {
                    out.push(at, word);
                    continue;
                }
            };
            let def = &self.items[target];
            if item.public
                && !def.public
                && matches!(
                    def.kind,
                    "record" | "struct" | "workspace" | "value" | "enum" | "address" | "error"
                )
                && (!matches!(item.kind, "fn" | "proc") || !code)
            {
                return Err(at.error("E86", "a public signature cannot expose a private type"));
            }
            out.push(at, &def.link);
        }
        Ok(())
    }
}

pub fn link(source: &str) -> Result<Package> {
    let mut tokens = Vec::new();
    let mut lexer = Lexer::new(source);
    loop {
        let t = lexer.next_token()?;
        if t.text.starts_with("aidm_") {
            return Err(t.error("E89", "aidm_ is reserved for module linkage"));
        }
        tokens.push(t);
        if t.text == "<eof>" {
            break;
        }
    }
    let index = Index::collect(&tokens)?;
    let mut out = Package {
        words: Vec::new(),
        origins: BTreeMap::new(),
        names: BTreeMap::new(),
    };
    for (name, &id) in &index.declarations {
        out.names
            .insert(index.items[id].link.clone(), name.join("::"));
    }
    let precision_only =
        !index.precisions.is_empty() && index.items.iter().all(|i| i.scope.is_empty());
    for group in 0..3 {
        for item in &index.items {
            let n = match (precision_only, item.kind) {
                (false, "fn") => 1,
                (false, "proc") => 2,
                _ => 0,
            };
            if n == group {
                index.emit(&tokens, item, &mut out)?;
            }
        }
    }
    out.push(tokens[tokens.len() - 1], "<eof>");
    Ok(out)
}
