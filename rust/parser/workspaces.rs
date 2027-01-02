//! Inline, naturally aligned fixed buffers. The source group and its
//! nominal identity are explicit until all calls have been resolved.
use super::*;

struct Bound<'s> {
    layout: &'s str,
    mode: Mode,
    fields: Vec<(Token<'s>, Type, usize)>,
}

type Shape<'s> = Vec<Option<(&'s str, Mode)>>;

#[derive(Default)]
pub(super) struct Spaces<'s> {
    pub pool: &'s [NameSlot],
    pub layouts: BTreeMap<&'s str, Vec<Member<'s>>>,
    active: BTreeMap<&'s str, Bound<'s>>,
    signatures: BTreeMap<&'s str, Shape<'s>>,
}

impl<'s> Spaces<'s> {
    pub fn contains(&self, name: &str) -> bool {
        self.active.contains_key(name)
    }

    pub fn clear(&mut self) {
        self.active.clear()
    }

    pub fn member(&self, base: Token<'s>, name: Token<'s>) -> Result<Token<'s>> {
        let group = &self.active[base.text];
        let first = name.text.as_bytes()[0];
        if (!first.is_ascii_alphabetic() && first != b'_') || reserved(name.text) {
            return Err(name.error("E03", "expected non-reserved identifier"));
        }
        let i = self.layouts[group.layout]
            .iter()
            .position(|f| f.name == name.text)
            .ok_or_else(|| {
                name.error(
                    "E51",
                    format!("unknown workspace field {}.{}", group.layout, name.text),
                )
            })?;
        Ok(Token {
            text: group.fields[i].0.text,
            ..base
        })
    }

    pub fn bind(
        &mut self,
        name: Token<'s>,
        layout: &'s str,
        mode: Mode,
    ) -> Result<(Token<'s>, Type)> {
        if !matches!(mode, Mode::Loan | Mode::Edit) {
            return Err(name.error("E94", "workspace requires loan or edit"));
        }
        let fields = &self.layouts[layout];
        if mode == Mode::Edit && !fields.iter().any(|f| f.ty.writable()) {
            return Err(name.error("E94", "read-only workspace requires loan"));
        }
        let Some((cell, tail)) = self.pool.split_first() else {
            return Err(name.error("E81", "missing workspace name storage"));
        };
        self.pool = tail;
        let aliases = cell.get_or_init(|| {
            fields
                .iter()
                .map(|f| format!("{}.{}", name.text, f.name))
                .collect()
        });
        let project = fields
            .iter()
            .zip(aliases)
            .map(|(f, alias)| {
                let mut ty = f.ty;
                if mode == Mode::Loan {
                    ty.mode = Mode::Loan;
                }
                (
                    Token {
                        text: alias.as_str(),
                        ..name
                    },
                    ty,
                    f.offset,
                )
            })
            .collect::<Vec<_>>();
        let first = project[0].1;
        self.active.insert(
            name.text,
            Bound {
                layout,
                mode,
                fields: project,
            },
        );
        // The placeholder is expanded once the complete parameter list is known.
        Ok((name, first))
    }

    pub fn parameters(
        &mut self,
        procedure: Token<'s>,
        params: &mut Vec<(Token<'s>, Type)>,
    ) -> Result<BTreeMap<usize, Projection>> {
        let mut positions = BTreeMap::new();
        if self.active.is_empty() {
            return Ok(positions);
        }
        let mut seen = BTreeSet::new();
        let mut shape = Vec::new();
        for (name, ty) in std::mem::take(params) {
            if !seen.insert(name.text) {
                return Err(name.error("E11", "duplicate parameter"));
            }
            if let Some(group) = self.active.get(name.text) {
                shape.push(Some((group.layout, group.mode)));
                let first = params.len();
                for &(part, ty, offset) in &group.fields {
                    positions.insert(
                        params.len(),
                        Projection {
                            first,
                            offset,
                            mode: group.mode,
                        },
                    );
                    params.push((part, ty));
                }
            } else {
                shape.push(None);
                params.push((name, ty));
            }
        }
        self.signatures.insert(procedure.text, shape);
        Ok(positions)
    }

    pub fn effects(&self, list: Vec<Effect<'s>>) -> Result<Vec<Effect<'s>>> {
        if self.active.is_empty() {
            return Ok(list);
        }
        let mut effects = Vec::new();
        for item in list {
            let Some(group) = self.active.get(item.name.text) else {
                effects.push(item);
                continue;
            };
            let write = item.at.text == "write";
            if write && group.mode != Mode::Edit || !write && item.at.text != "read" {
                return Err(item
                    .name
                    .error("E94", "workspace access is incompatible with its borrow"));
            }
            for &(part, ty, _) in &group.fields {
                if !write || ty.writable() {
                    effects.push(Effect {
                        at: item.at,
                        name: Token {
                            text: part.text,
                            ..item.name
                        },
                        success: None,
                        fields: None,
                    });
                }
            }
        }
        Ok(effects)
    }
}

impl<'s> Parser<'s> {
    pub(super) fn workspace(&mut self) -> Result<()> {
        self.expect("workspace")?;
        let name = self.name()?;
        self.unique(name)?;
        self.expect("{")?;
        let mut fields = Vec::new();
        let mut seen = BTreeSet::new();
        let (mut cursor, mut alignment) = (0u64, 1u64);
        while self.current.text != "}" {
            let key = self.name()?;
            if !seen.insert(key.text) || key.text == "_" {
                return Err(key.error("E11", "expected a unique workspace field"));
            }
            if fields.len() >= 64 {
                return Err(key.error("E04", "expected at most 64 workspace buffers"));
            }
            self.expect(":")?;
            let at = self.current;
            let mode = if self.accept("loan")? {
                Mode::Loan
            } else {
                self.accept("edit")?;
                Mode::Edit
            };
            if self.current.text != "buffer" {
                return Err(self
                    .current
                    .error("E04", "workspace members must be fixed buffers"));
            }
            let (_, mut ty) = self.param_type(key)?;
            if !ty.buffer {
                return Err(at.error("E04", "expected a fixed buffer type"));
            }
            ty.mode = mode;
            self.expect(";")?;
            let (align, stride) = if let Some(id) = ty.record {
                let r = &self.records[id];
                (u64::from(r.alignment), r.bytes as u64)
            } else {
                let word = u64::from(ty.width / 8);
                (word, word)
            };
            alignment = alignment.max(align);
            let start = cursor.next_multiple_of(align);
            cursor = start + stride * u64::from(ty.count);
            if cursor > i32::MAX as u64 {
                return Err(key.error("E04", "workspace exceeds the addressable byte limit"));
            }
            fields.push(Member {
                name: key.text,
                ty,
                offset: start as usize,
            });
        }
        self.expect("}")?;
        if fields.is_empty() {
            return Err(name.error("E04", "workspace needs a buffer"));
        }
        if cursor.next_multiple_of(alignment) > i32::MAX as u64 {
            return Err(name.error(
                "E04",
                "workspace alignment exceeds the addressable byte limit",
            ));
        }
        self.spaces.layouts.insert(name.text, fields);
        Ok(())
    }

    pub(super) fn group_arguments(&mut self, name: Token<'s>, args: Vec<Id>) -> Result<Vec<Id>> {
        let Some(formals) = self.spaces.signatures.get(name.text) else {
            return Ok(args);
        };
        if formals.len() != args.len() {
            return Err(name.error(
                "E77",
                format!(
                    "expected {} arguments including workspace borrows",
                    formals.len()
                ),
            ));
        }
        let mut result = Vec::new();
        for (&formal, id) in formals.iter().zip(args) {
            let Some((layout, mode)) = formal else {
                result.push(id);
                continue;
            };
            let at = self.exprs[id].at;
            let bad = || at.error("E77", "workspace requires the matching explicit borrow");
            let Expr::Reference(token, mutable, None) = self.exprs[id].kind else {
                return Err(bad());
            };
            if mutable != (mode == Mode::Edit) {
                return Err(bad());
            }
            let actual = self
                .spaces
                .active
                .get(token.text)
                .filter(|a| a.layout == layout && (!mutable || a.mode == Mode::Edit))
                .ok_or_else(|| {
                    token.error(
                        "E77",
                        "expected the same workspace declaration and compatible access",
                    )
                })?;
            for &(field, ty, _) in &actual.fields {
                let part = Token {
                    text: field.text,
                    ..token
                };
                result.push(self.exprs.len());
                self.exprs.push(Expression {
                    at,
                    kind: Expr::Reference(part, mutable && ty.writable(), None),
                    induction: None,
                });
            }
        }
        Ok(result)
    }

    pub(super) fn untouched(&mut self, at: Token<'s>, name: Token<'s>) -> Result<Id> {
        let group = &self.spaces.active[name.text];
        let members: Vec<_> = group
            .fields
            .iter()
            .filter(|(_, ty, _)| ty.writable())
            .map(|(field, _, _)| Token {
                text: field.text,
                ..name
            })
            .collect();
        if members.is_empty() {
            return Err(name.error("E71", "unwritten requires an editable workspace"));
        }
        let mut terms: Vec<_> = members
            .into_iter()
            .map(|t| self.push(at, Expr::Outcome(t)))
            .collect();
        while terms.len() > 1 {
            terms = terms
                .chunks(2)
                .map(|pair| {
                    if pair.len() == 1 {
                        pair[0]
                    } else {
                        self.push(Token { text: "&&", ..at }, Expr::Binary(pair[0], pair[1]))
                    }
                })
                .collect()
        }
        Ok(terms[0])
    }
}

#[cfg(test)]
mod tests {
    use crate::{Target, compile};

    #[test]
    fn address_one_group_and_reject_a_different_nominal_layout() {
        let text = "workspace A{tag:loan buffer<u32,1>; cells:buffer<u64,2>;}
            workspace B{tag:loan buffer<u32,1>; cells:buffer<u64,2>;}
            internal proc write_one(w:edit A)->u32 uses[read(w),write(w)]{
                w.cells[1]=82; return w.tag[0];
            }
            proc run(data:edit A, index:u32)->u32 uses[read(data),write(data)]{
                return write_one(&mut data);
            }";
        let ir = compile(text, Target::Aarch64).unwrap().llvm_ir();
        assert!(ir.contains("define i32 @run(ptr %p0, i32 %p2)"));
        assert!(ir.contains("%p1 = getelementptr i8, ptr %p0, i32 8"));
        assert!(!ir.contains("alloca"));
        let wrong = text.replace("data:edit A", "data:edit B");
        assert_eq!(compile(&wrong, Target::Aarch64).err().unwrap().code, "E77");
    }

    #[test]
    fn declared_alignment_does_not_change_word_width() {
        for align in [4, 8, 16, 32, 64] {
            let source = format!(
                "struct A layout(size={align},align={align}){{x:u32 at 0;}}
                workspace W{{first:buffer<u32,1>; row:buffer<A,3>; last:buffer<u32,2>;}}
                proc f(w:edit W)->u32 uses[read(w),write(w)]{{
                    w.row[2].x=w.first[0]; w.last[1]=4;
                    return w.row[2].x;
                }}"
            );
            let ir = compile(&source, Target::Wasm32).unwrap().llvm_ir();
            assert!(ir.contains(&format!("%p1 = getelementptr i8, ptr %p0, i32 {align}")));
            assert!(ir.contains(&format!(
                "%p2 = getelementptr i8, ptr %p0, i32 {}",
                4 * align
            )));
            assert!(ir.contains("load i32,"));
        }
    }

    #[test]
    fn alignment_and_aggregate_size_are_checked_before_codegen() {
        for fields in [
            "x:buffer<u32,536870911>; y:buffer<u32,1>;",
            "x:buffer<u64,1>; y:buffer<u32,536870909>;",
        ] {
            let text = format!("workspace W{{{fields}}} proc f()->u32 uses[]{{return 0;}}");
            for target in [Target::Wasm32, Target::Aarch64] {
                assert_eq!(compile(&text, target).err().unwrap().code, "E04");
            }
        }
    }
}
