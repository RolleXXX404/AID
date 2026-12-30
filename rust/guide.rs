//! Offline guide compiled into aidc-rs. The installed binary needs no
//! checkout, example files, interpreter or solver to display a topic.
use crate::diagnostic::{explain, quoted};
use std::fmt::Write as _;

const USAGE: &str = "aid guide [ТЕМА | E24 | --search СЛОВА] [--json | --example]
  aid guide bounds
  aid guide --search память
  aid guide retry --example | aid check -
";

struct Topic<'a> {
    name: &'a str,
    title: &'a str,
    aliases: Vec<&'a str>,
    doc: &'a str,
    codes: Vec<&'a str>,
    text: &'a str,
    example: &'a str,
}

fn catalog(data: &str) -> Vec<Topic<'_>> {
    data.trim()
        .strip_prefix('@')
        .expect("embedded guide header")
        .split("\n@")
        .map(|record| {
            let (header, body) = record.split_once('\n').expect("guide body");
            let fields = header.split('|').collect::<Vec<_>>();
            let [name, title, aliases, doc, codes] = fields.as_slice() else {
                unreachable!("guide header")
            };
            let (text, example) = body.split_once("\n===\n").expect("guide example");
            Topic {
                name,
                title,
                aliases: aliases.split_whitespace().collect(),
                doc,
                codes: codes.split_whitespace().collect(),
                text,
                example,
            }
        })
        .collect()
}

fn words(values: &[&str]) -> String {
    values
        .iter()
        .map(|x| quoted(x))
        .collect::<Vec<_>>()
        .join(",")
}

impl Topic<'_> {
    fn matches(&self, query: &[&str]) -> bool {
        let mut terms = vec![self.name, self.title, self.text, self.example];
        terms.extend_from_slice(&self.aliases);
        terms.extend_from_slice(&self.codes);
        terms.extend(self.codes.iter().filter_map(|s| explain(s)));
        let index = terms.join(" ").to_lowercase();
        query.iter().all(|word| index.contains(word))
    }

    fn json(&self) -> String {
        format!(
            r#"{{"name":{},"title":{},"aliases":[{}],"doc":{},"codes":[{}],"text":{},"example":{}}}"#,
            quoted(self.name),
            quoted(self.title),
            words(&self.aliases),
            quoted(self.doc),
            words(&self.codes),
            quoted(self.text),
            quoted(&format!("{}\n", self.example))
        )
    }
}

/// Render arguments following `guide`. Keep this data-only even for
/// `--example`. A caller chooses whether to compile the returned source.
pub fn render(args: &[String]) -> Result<String, String> {
    let mut format = None;
    let mut query = Vec::new();
    for word in args.iter().map(String::as_str) {
        if matches!(word, "--json" | "--example") {
            if format.replace(word).is_some() {
                return Err("Выберите один формат вывода".into());
            }
        } else {
            query.push(word);
        }
    }
    let data = include_str!("../guide.txt").replace("\r\n", "\n");
    let mut topics = catalog(&data);
    let mut diagnostic = None;
    let mut detail = false;
    match query.as_slice() {
        ["--help" | "-h"] if format.is_none() => return Ok(USAGE.to_string()),
        [] | ["--list"] => {}
        ["--search", tail @ ..] => {
            let phrase = tail.join(" ").to_lowercase();
            let terms = phrase.split_whitespace().collect::<Vec<_>>();
            if terms.is_empty() {
                return Err("Укажите слова для поиска".into());
            }
            topics.retain(|t| t.matches(&terms));
        }
        [name] => {
            detail = true;
            let key = name.to_lowercase();
            let code = key.to_uppercase();
            if let Some(hint) = explain(&code) {
                topics.retain(|t| t.codes.contains(&code.as_str()));
                diagnostic = Some((code, hint));
            } else {
                topics.retain(|t| t.name == key || t.aliases.contains(&key.as_str()));
            }
        }
        _ => return Err(USAGE.trim_end().into()),
    }
    if topics.is_empty() || detail && topics.len() != 1 {
        return Err("Тема не найдена. Список тем выводит aid guide".into());
    }
    if format == Some("--json") {
        let entries = topics.iter().map(Topic::json).collect::<Vec<_>>().join(",");
        let extra = diagnostic.map_or_else(String::new, |(code, help)| {
            format!(
                r#","diagnostic":{{"code":{},"help":{}}}"#,
                quoted(&code),
                quoted(help)
            )
        });
        return Ok(format!(
            "{{\"format\":\"aid.guide\",\"version\":1,\"topics\":[{entries}]{extra}}}\n"
        ));
    }
    if format == Some("--example") {
        if !detail {
            return Err("Для --example укажите одну тему или код".into());
        }
        return Ok(format!("{}\n", topics[0].example));
    }
    if !detail {
        let mut result = format!("{USAGE}\n");
        for t in topics {
            writeln!(result, "  {:<16} {}", t.name, t.title).unwrap();
        }
        return Ok(result);
    }
    let t = &topics[0];
    let head = diagnostic.map_or_else(String::new, |(code, hint)| format!("{code}  {hint}\n\n"));
    let codes = if t.codes.is_empty() {
        String::new()
    } else {
        format!("  {}", t.codes.join(" "))
    };
    Ok(format!(
        "{head}{}  ·  {}\n\n{}\n\n{}\n\n{}{codes}\n",
        t.title, t.name, t.text, t.example, t.doc
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn embedded_examples_and_diagnostic_coverage() {
        let mut names = BTreeSet::new();
        let mut codes = BTreeSet::new();
        let data = include_str!("../guide.txt").replace("\r\n", "\n");
        for t in catalog(&data) {
            for label in std::iter::once(t.name).chain(t.aliases) {
                assert_eq!(label.to_lowercase(), label);
                assert!(names.insert(label));
            }
            for code in t.codes {
                assert!(explain(code).is_some() && codes.insert(code));
                assert_eq!(
                    render(&[code.into(), "--example".into()]).unwrap(),
                    format!("{}\n", t.example)
                );
            }
            crate::compile(t.example, crate::Target::Aarch64)
                .unwrap_or_else(|e| panic!("{} {e}", t.name));
        }
        assert_eq!(
            codes.len(),
            include_str!("../diagnostic-help.txt").lines().count()
        );
    }

    #[test]
    fn unknown_and_ambiguous_examples_do_not_print_source() {
        for words in [
            vec!["e00"],
            vec!["--search"],
            vec!["--example"],
            vec!["--example", "--json", "loops"],
            vec!["--search", "память", "--example"],
        ] {
            assert!(render(&words.into_iter().map(String::from).collect::<Vec<_>>()).is_err());
        }
        assert!(
            render(&["--search".into(), "ПАМЯТЬ".into()])
                .unwrap()
                .contains("workspace")
        );
    }
}
