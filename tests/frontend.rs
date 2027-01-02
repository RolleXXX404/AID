//! Conformance tests runnable with cargo test --offline --locked.
use aidc::{Target, compile};
use std::fs;
use std::path::Path;
use std::process::Command;

const IPC: &str = include_str!("../examples/ipc.aid");
const WIRE: &str = include_str!("../examples/wire/msg_info.aid");
const RING: &str = include_str!("../examples/ring.aid");
const MEMORY: &str = include_str!("../examples/memory.aid");
const FROZEN: &str = include_str!("../verification/ipc.ll");

fn error(src: &str, code: &str) {
    let err = compile(src, Target::Aarch64)
        .err()
        .expect("expected rejection");
    assert_eq!(err.code, code, "{err}");
}

#[test]
fn checked_widths_cancel_only_with_defined_subtractions() {
    for ty in ["i32", "i64", "u32", "u64"] {
        let src = format!(
            "record Window {{hi:{ty};lo:{ty};}}
             proc inside(w:edit Window,mid:{ty},lower:bool)->bool uses[read(w),write(w)]
             ensures [result => w.hi-w.lo < old(w.hi)-old(w.lo)] {{
                 guard w.lo>=0 && w.lo<mid && mid<w.hi && w.hi<=9 else return false;
                 if lower {{w.lo=mid;}} else {{w.hi=mid;}}
                 return true;
             }}"
        );
        let m = compile(&src, Target::Aarch64).unwrap();
        let scripts = m.postconditions_smt2().unwrap();
        assert!(scripts[0].1.contains(" m0_0) (bv"));
        assert!(scripts[0].1.contains(" m0_1) (bv"));
        error(&src.replace("mid<w.hi", "mid<=w.hi"), "E72");
        let unguarded = src.replace("return false", "return true");
        error(&unguarded, "E72");
    }
}

#[test]
fn comparison_strategy_tracks_field_writes_even_when_values_match() {
    let src = "record Window { hi:i64; lo:i64; }
        proc order(w:edit Window, mid:i64, upper:bool)->bool uses[read(w),write(w)]
        ensures [true || w.hi-w.lo < old(w.hi)-old(w.lo)] {
            if upper {w.hi=mid;} else {w.lo=mid;}
            return true;
        }";
    for (edit, preserved) in [
        ("if upper {if upper {} else {}} else {}", true),
        ("if upper {let k=w.hi;}", true),
        ("w.hi=w.hi;", false),
        ("let k=w.hi; w.hi=mid; w.hi=k;", false),
        ("if upper {w.lo=w.lo;}", false),
        ("if upper {if upper {w.hi=w.hi;}} else {}", false),
    ] {
        let changed = src.replace("return true;", &format!("{edit} return true;"));
        let m = compile(&changed, Target::Aarch64).unwrap();
        let scripts = m.postconditions_smt2().unwrap();
        for field in [" m0_0) (bvslt ", " m0_1) (bvslt "] {
            assert_eq!(scripts[0].1.contains(field), preserved, "{edit} {field}");
        }
    }
}

#[test]
fn joined_flags_reuse_one_checked_version_and_forget_a_written_subject() {
    let head = "proc f(x:u32, b:bool, p:bool, q:bool, t:loan view<u32,4>)->u32 uses[read(t)]{
        let mut i=x; let safe=i<4; let primary=safe && p; let backup=q && safe;";
    let source = |body: &str| format!("{head}{body} guard ok else return 9; return t[i];}}");
    for body in [
        "let ok=when(b){true->primary;else->backup;};",
        "let ok=(safe && p) || (q && safe);",
        "let mut ok=primary; if b{ok=backup;}",
    ] {
        let ir = compile(&source(body), Target::Aarch64).unwrap().llvm_ir();
        assert_eq!(ir.matches("icmp ult i32").count(), 1);
        error(&source(&format!("{body} if b{{i=i;}}")), "E24");
    }
    for body in [
        "let ok=primary || q;",
        "let ok=primary || (!safe && q);",
        "let mut ok=primary; if b{i=8;ok=backup;}",
        "let mut ok=primary; if b{ok=false;}",
        "let mut ok=primary; if b{ok=!safe;}",
    ] {
        error(&source(body), "E24");
    }
}

#[test]
fn interval_tests_preserve_one_observation_and_project_both_edges() {
    let quick = "proc f(s:signal<u32>)->u32 uses[acquire(s)]
        ensures[reads(s)==1,observed(s,0) in 4..=9=>result==3,
                 observed(s,0) !in 4..=9=>result==0]{
        guard acquire(s) in 4..10 else return 0;return 3;}";
    let m = compile(quick, Target::Aarch64).unwrap();
    assert_eq!(m.llvm_ir().matches("load atomic").count(), 1);
    assert!(m.llvm_ir().contains("icmp ule i32"));
    error(&quick.replace("in 4..10", "in 4..=10"), "E72");
    let retry = "proc r(n:u32,a:loan view<u32,4>)->u32 uses[read(a)]{
        do limit 2 {} when n in 0..4 exhausted return a[n];return n-4;}";
    compile(retry, Target::Aarch64).unwrap();
    error(&retry.replace("0..4", "0..5"), "E24");
    error(&retry.replace("n-4", "n-5"), "E16");
}

#[test]
fn checked_range_calls_cannot_lend_facts_to_a_new_version() {
    let s = include_str!("../examples/systems/interval.aid");
    for target in [
        Target::Aarch64,
        Target::Riscv64,
        Target::X86_64,
        Target::Wasm32,
    ] {
        compile(s, target).unwrap();
    }
    error(
        &s.replace("guard s.head in 1..5", "guard s.head in 1..6"),
        "E76",
    );
    let div = "fn d(x:i64)->i64 ensures [result !in -1..=0] {
        guard x !in -1..=0 else return 1;return x;}
        proc f(n:i64,x:i64)->i64 uses[]{let mut k=d(x);return n/k;}";
    compile(div, Target::X86_64).unwrap();
    error(&div.replace("return n/k", "k=x;return n/k"), "E17");
    error(&div.replace("result !in -1..=0", "result!=0"), "E16");
    error(&div.replace("result !in -1..=0", "result!= -1"), "E17");
}

#[test]
fn library_line_endings_match_the_cli_for_comments_and_diagnostics() {
    for ending in ["\n", "\r\n", "\r"] {
        let decoder = format!("// проверка\n{IPC}").replace('\n', ending);
        assert_eq!(
            compile(&decoder, Target::Aarch64).unwrap().llvm_ir(),
            FROZEN
        );
        let src = "// первая\n// вторая\n  @".replace('\n', ending);
        let err = compile(&src, Target::Aarch64).err().unwrap();
        assert_eq!((err.code, err.line, err.column), ("E01", 3, 3));
    }
}

#[test]
fn ipc_and_wire_use_the_frozen_decoder() {
    for target in [
        Target::Aarch64,
        Target::Riscv64,
        Target::X86_64,
        Target::Wasm32,
    ] {
        let module = compile(IPC, target).unwrap();
        assert_eq!(module.symbols().collect::<Vec<_>>(), ["ipc_extra"]);
        assert_eq!(module.llvm_ir(), FROZEN);
        let wire = compile(WIRE, target).unwrap();
        assert!(wire.llvm_ir().starts_with(FROZEN));
        assert_eq!(
            wire.symbols().collect::<Vec<_>>(),
            ["ipc_extra", "ipc_encode"]
        );
    }
}

#[test]
fn slots_and_signals_are_not_wasm_values() {
    for source in [MEMORY, RING] {
        let err = compile(source, Target::Wasm32).err().unwrap();
        assert_eq!(err.code, "E07");
    }
}

#[test]
fn no_write_before_cancel_and_release_last() {
    let module = compile(RING, Target::Aarch64).unwrap();
    let ir = module.llvm_ir();
    let (prefix, committed) = ir.split_once("b1:\n").unwrap();
    assert!(prefix.contains("ret i32 1"));
    assert!(!prefix.contains("store"));
    assert_eq!(committed.matches("store i64").count(), 8);
    assert_eq!(ir.matches("store atomic").count(), 1);
    assert!(
        committed.contains("store atomic i32 %p0next, ptr %p0tail release, align 4\n  ret i32 0")
    );
}

#[test]
fn rv64_uses_signed_extension_for_calls_only() {
    let ir = compile(MEMORY, Target::Riscv64).unwrap().llvm_ir();
    assert!(ir.contains("define signext i32 @distance(ptr %p0, i32 signext %p1)"));
    assert!(ir.contains("load atomic i32, ptr %p0 acquire, align 4"));
    assert!(ir.contains("icmp ult i64"));
    let ir = compile(RING, Target::Riscv64).unwrap().llvm_ir();
    assert!(ir.contains("i32 signext %p0next"));
}

#[test]
fn ordinary_bounds_handle_min_and_max() {
    let src =
        "proc f(x:u64)->u64 uses[] {guard x != 0xffff_ffff_ffff_ffff else {return 0;} return x+1;}";
    compile(src, Target::Aarch64).unwrap();
    error(&src.replace("!=", "<="), "E16");
    error("proc f(x:u64)->u64 uses[]{return x*x;}", "E16");
    error(
        "proc f(x:u64)->u64 uses[]{return bits(x,0xffff_ffff_ffff_ffff,1);}",
        "E14",
    );
    error(
        "proc f(x:u64)->u64 uses[]{return bits(x,1,0xffff_ffff_ffff_ffff);}",
        "E14",
    );
    error("proc f(x:u32)->u32 uses[]{return x << 32;}", "E15");
    compile(
        "proc f(x:u32)->u32 uses[]{if 32 <= x {return 0;}else{return 1 << x;}}",
        Target::Aarch64,
    )
    .unwrap();
}

#[test]
fn wrong_resource_paths() {
    let err = compile(include_str!("../verification/broken.aid"), Target::Aarch64)
        .err()
        .unwrap();
    assert_eq!((err.code, err.line, err.column), ("E32", 3, 5));
    let s = "proc f(q:slot<u32,1>, x:u32)->u32 uses[publish(q) on 0]{";
    for (body, code) in [
        (
            "guard x==0 else {stage q[0]=x;cancel q->1;}publish q->0;}",
            "E32",
        ),
        (
            "let n=add_checked(x,1) else {return 1;}cancel q->1;}",
            "E30",
        ),
        ("stage q[0]=x; stage q[0]=1; cancel q->1;}", "E35"),
        ("stage q[0]=x; publish q->x;}", "E31"),
        ("cancel q->x;}", "E33"),
        ("let x = q;cancel q->1;}", "E11"),
    ] {
        error(&format!("{s}{body}"), code);
    }
}

#[test]
fn all_64_fields_are_required() {
    let mut src = String::from("proc f(q:slot<u64,64>)->u32 uses[publish(q) on 0]{");
    for i in 0..64 {
        src.push_str(&format!("stage q[{i}]={i};"));
    }
    src.push_str("publish q->0;}");
    let ir = compile(&src, Target::X86_64).unwrap().llvm_ir();
    assert_eq!(ir.matches("store i64").count(), 64);
    error(&src.replace("stage q[63]=63;", ""), "E32");
}

#[test]
fn wire_rejects_bad_layout_and_truncation() {
    error(&WIRE.replace("16..20", "15..20"), "E41");
    error(&WIRE.replace("16..20", "17..20"), "E42");
    error(&WIRE.replace("extended=1", "extended=2"), "E46");
    error(&WIRE.replace("label=label", "words=label"), "E45");
    compile(
        "wire W:u64 {x:0..64;} proc f(n:u64)->u64 uses[]{return W.pack(x=W.x(n));}",
        Target::Aarch64,
    )
    .unwrap();
}

#[test]
fn evaluation_order_survives_wire_packing() {
    let src = "wire W:u32 {low:0..16;high:16..32;}
        proc f(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)]{
            return W.pack(high=W.low(acquire(b)),low=W.low(acquire(a)));
        }";
    let ir = compile(src, Target::Aarch64).unwrap().llvm_ir();
    let first = ir.find("ptr %p1 acquire").unwrap();
    let second = ir.find("ptr %p0 acquire").unwrap();
    assert!(first < second && second < ir.find("shl").unwrap());
}

#[test]
fn lexical_positions_and_literal_limits() {
    let src = "// много байтов\nproc f()->u32 uses[]{\n\treturn @;\n}";
    let err = compile(src, Target::Aarch64).err().unwrap();
    assert_eq!((err.code, err.line, err.column), ("E01", 3, 9));
    error(
        "proc f()->u64 uses[]{return 0x1_0000_0000_0000_0000;}",
        "E10",
    );
    error("proc f()->u64 uses[]{return 0x1__1;}", "E02");
}

#[test]
fn cli_preserves_existing_files_on_failure() {
    let dir = std::env::temp_dir().join(format!("aidc-cli-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let input = dir.join("source file.aid");
    let output = dir.join("result.ll");
    let compiler = Path::new(env!("CARGO_BIN_EXE_aidc-rs"));
    fs::write(&input, "proc f()->u32 uses[]{}").unwrap();
    fs::write(&output, "preserve").unwrap();
    let bad = Command::new(compiler)
        .arg("raw")
        .arg(&input)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("E36"));
    assert_eq!(fs::read_to_string(&output).unwrap(), "preserve");
    fs::write(&input, IPC.replace('\n', "\r\n")).unwrap();
    let good = Command::new(compiler)
        .arg("raw")
        .arg(&input)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(good.status.success());
    assert_eq!(fs::read_to_string(&output).unwrap(), FROZEN);
    let alias = dir.join("alias.aid");
    fs::hard_link(&input, &alias).unwrap();
    let bad = Command::new(compiler)
        .arg("raw")
        .arg(&input)
        .arg("-o")
        .arg(&alias)
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert_eq!(
        fs::read_to_string(&input).unwrap(),
        IPC.replace('\n', "\r\n")
    );
    #[cfg(unix)]
    for path in [&input, &alias] {
        let bad = Command::new(compiler)
            .args(["raw", "-", "-o"])
            .arg(path)
            .stdin(fs::File::open(&input).unwrap())
            .output()
            .unwrap();
        assert!(!bad.status.success());
        assert!(String::from_utf8_lossy(&bad.stderr).contains("overwrite"));
        assert_eq!(
            fs::read_to_string(&input).unwrap(),
            IPC.replace('\n', "\r\n")
        );
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn nested_input_limits_are_diagnostics() {
    let source = |expr: &str| format!("proc f(x:u32)->u32 uses[]{{return {expr};}}");
    let nested = format!("{}x{}", "(".repeat(256), ")".repeat(256));
    error(&source(&nested), "E90");
    let chain = format!("{}x", "x | ".repeat(512));
    error(&source(&chain), "E90");
    let nested_blocks = format!(
        "proc f(x:u32)->u32 uses[]{{{}return 0;{}}}",
        "guard x!=0 else {".repeat(256),
        "}return 0;".repeat(256)
    );
    error(&nested_blocks, "E90");
}

#[test]
fn joins_merge_values_without_merging_slot_identity() {
    let source = include_str!("../examples/notify.aid");
    for target in [Target::Aarch64, Target::Riscv64, Target::X86_64] {
        let ir = compile(source, target).unwrap().llvm_ir();
        assert_eq!(ir.matches("phi i64").count(), 2);
        assert!(ir.contains("phi i64 [ 28, %b3 ], [ 29, %b6 ]"));
        assert_eq!(ir.matches("store atomic").count(), 1);
        assert_eq!(ir.matches("store i64").count(), 8);
    }
    error(&source.replace("stage q[3] = 0;", ""), "E37");
    error(&source.replace("stage q[4] = 0;", "stage q[3] = 0;"), "E35");
    error(&source.replace("stage q[4] = 0;", ""), "E32");
}

#[test]
fn joins_keep_only_dominating_names_and_live_ranges() {
    let get = "proc f(v:view<u32,8>,i:u32)->u32 uses[read(v)]{
        if i<4 {let t=0;}else{guard i<8 else{return 0;}let t=1;}
        return v[i];}";
    compile(get, Target::Wasm32).unwrap();
    error(&get.replace("i<8", "i<=8"), "E24");
    error(&get.replace("return v[i];", "return t;"), "E13");
    let single = "proc f(x:u32)->u32 uses[]{ if x>=32 {return 1;}else{} return 1<<x;}";
    compile(single, Target::Aarch64).unwrap();
    error(&single.replace("return 1;", ""), "E15");
}

#[test]
fn nested_and_checked_joins_have_real_predecessors() {
    let source = "proc f(q:slot<u32,1>,x:u32)->u32 uses[publish(q) on 0]{
        if x<4 { if x==0 {stage q[0]=1;}else{stage q[0]=2;} }
        else {let n=mul_checked(x,2) else {cancel q->1;} stage q[0]=n;}
        publish q->0;}";
    let ir = compile(source, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(ir.matches("phi i32").count(), 2);
    assert!(ir.contains("phi i32 [ %v3, %b5 ], [ %v6, %b8 ]"));
}

#[test]
fn only_fully_observed_receipts_can_be_consumed() {
    let source = include_str!("../examples/completion.aid");
    let module = compile(source, Target::Aarch64).unwrap();
    let ir = module.llvm_ir();
    assert_eq!(ir.matches("load volatile i64").count(), 4);
    assert_eq!(ir.matches("store atomic").count(), 1);
    assert!(ir.contains("store atomic i32 %p0next, ptr %p0head release"));
    assert_eq!(compile(source, Target::Wasm32).err().unwrap().code, "E07");
    error(&source.replace("read(c), ", ""), "E21");
    error(&source.replace("c[2]", "c[1]"), "E38");
    error(&source.replace("retain c -> 2", "retain c -> 0"), "E33");
    error(&source.replace("consume c -> 0", "publish c -> 0"), "E20");
    error(&source.replace("consume c -> 0", "return 0"), "E30");
}

#[test]
fn join_intersects_read_sets_and_excludes_retained_arm() {
    let source = "proc f(c:receipt<u32,2>, x:u32)->u32 uses[read(c),consume(c) on 0]{
        if x==0 {let a=c[0];}else{let b=c[1];}
        let n=c[0]; consume c->0;}";
    error(source, "E38");
    let ok = source.replace("let a=c[0];", "retain c->1;");
    compile(&ok, Target::Aarch64).unwrap();
}

#[test]
fn fuse_compatible_capacity_checks_only() {
    let source = "proc f(n:u32)->u32 uses[]{
        guard n>=1 else{return 7;}
        guard n<=256 else{return 7;}
        guard (n & (n-1))==0 else{return 7;}
        return n-1;}";
    let module = compile(source, Target::Aarch64).unwrap();
    let ir = module.llvm_ir();
    assert_eq!(ir.matches("br i1").count(), 1);
    assert!(ir.contains("and i32 %v1, 4294967040"));
    assert_eq!(module.llvm_ir_unfused().matches("br i1").count(), 3);
    let compact = source.replace("n>=1 else{return 7;}\n        guard n<=256", "n in 1..257");
    let m = compile(&compact, Target::Aarch64).unwrap();
    assert_eq!(m.llvm_ir_unfused().matches("br i1").count(), 2);
    assert_eq!(m.llvm_ir().matches("br i1").count(), 1);
    assert!(m.llvm_ir().contains("and i32 %v1, 4294967040"));
    for other in [
        source.replace("256", "255"),
        source.replace("n>=1", "n>0"),
        source.replacen("return 7;", "return 3;", 1),
        source.replace("n-1)", "n-%1)"),
        compact.replace("1..257", "2..257"),
        compact.replace("1..257", "1..=257"),
        compact.replacen("return 7;", "return 3;", 1),
        compact.replace("u32", "i32"),
        compact.replace("n-1)", "n-%1)"),
    ] {
        let module = compile(&other, Target::Aarch64).unwrap();
        assert_eq!(module.llvm_ir(), module.llvm_ir_unfused());
    }
    error(&source.replace("n-1;", "n-2;"), "E16");
    error(&compact.replace("1..257", "0..257"), "E16");
}

#[test]
fn every_limit_in_both_word_sizes() {
    for width in [32, 64] {
        for power in 0..width {
            let k = 1u64 << power;
            let source = format!(
                "proc fits(n:u{width})->u32 uses[]{{guard n>=1 else{{return 0;}}
                guard n<={k} else{{return 0;}}guard (n & (n-1))==0 else{{return 0;}}
                return 1;}}"
            );
            let module = compile(&source, Target::Aarch64).unwrap();
            assert_eq!(module.llvm_ir().matches("br i1").count(), 1);
            let mask = (1u128 << width) - u128::from(k);
            assert!(
                module
                    .llvm_ir()
                    .contains(&format!("and i{width} %v1, {mask}"))
            );
        }
    }
}

#[test]
fn typed_record_dispatch_and_release_order() {
    let source = include_str!("../examples/protocol/dispatch.aid");
    for target in [Target::Aarch64, Target::Riscv64, Target::X86_64] {
        let ir = compile(source, target).unwrap().llvm_ir();
        assert_eq!(ir.matches("load volatile i64").count(), 2);
        assert_eq!(ir.matches("phi i32").count(), 2);
        assert_eq!(ir.matches("store i32 0, ptr").count(), 2);
        assert!(ir.find("%p1tail release").unwrap() < ir.find("%p0head release").unwrap());
    }
    error(&source.replace("Status.Ok;", "Kind.Data;"), "E55");
    error(&source.replace("on Status.Ok", "on 0"), "E55");
    error(&source.replace("src.value", "src.tag"), "E38");
    error(&source.replace("dst.flags", "dst.unknown"), "E51");
    error(&source.replace("stage dst.tag = tag;", ""), "E32");
    error(
        &source.replace("ordered [dst, src]", "ordered [src, src]"),
        "E60",
    );
    error(
        &source.replace("publish dst, consume src", "consume src, publish dst"),
        "E61",
    );
    error(
        &source.replace("cancel dst, retain src", "cancel dst, cancel dst"),
        "E61",
    );
}

#[test]
fn constants_are_checked_and_enums_remain_nominal() {
    let source = "const WIDTH:u32=1<<2; enum Op:u32{A=WIDTH;B=WIDTH+1;}
        error Status:u32{Ok=0; Bad=1;} const GOOD:Status=Status.Ok;
        proc test(x:Op)->Status uses[]{if x==Op.A{return GOOD;}else{return Status.Bad;}}";
    let ir = compile(source, Target::Wasm32).unwrap().llvm_ir();
    assert!(ir.contains("icmp eq i32 %p0, 4"));
    for (before, after, code) in [
        ("1<<2", "1<<32", "E15"),
        ("1<<2", "0-1", "E16"),
        ("1<<2", "x", "E53"),
        ("B=WIDTH+1", "B=WIDTH", "E52"),
        ("return GOOD;", "return Op.A;", "E55"),
        ("x==Op.A", "x==4", "E55"),
        ("x==Op.A", "x==Status.Bad", "E55"),
        ("x==Op.A", "x<Op.B", "E55"),
        ("return GOOD;", "return 0;", "E55"),
    ] {
        error(&source.replace(before, after), code);
    }
}

#[test]
fn two_independent_field_masks_and_phis() {
    let src = "proc f(a:slot<u32,1>,b:slot<u64,1>,x:u32)->u32
        uses[publish(b) on 0,publish(a) on 0] ordered [b,a] {
        if x==0{stage a[0]=1;stage b[0]=2;}else{stage b[0]=3;stage a[0]=4;}
        finish [publish b,publish a]->0;}";
    let text = compile(src, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(text.matches("phi i32").count(), 1);
    assert_eq!(text.matches("phi i64").count(), 1);
    assert!(text.find("%p1tail release").unwrap() < text.find("%p0tail release").unwrap());
    error(&src.replace("stage a[0]=1;", ""), "E37");
    error(&src.replace("stage b[0]=3;", "stage a[0]=3;"), "E35");
}

#[test]
fn deeply_nested_contracts_and_constants_are_diagnostics() {
    let source = |expr: &str| format!("proc f(x:u32)->u32 uses[] ensures [{expr}] {{return x;}}");
    error(&source(&format!("{}(result==x)", "!".repeat(256))), "E90");
    let chain = format!("{}result==x", "result==x && ".repeat(512));
    error(&source(&chain), "E90");
    let constant = format!(
        "const N:u32={}1;proc f()->u32 uses[]{{return N;}}",
        "1 | ".repeat(512)
    );
    error(&constant, "E90");
}

#[test]
fn contracts_reject_invalid_types_before_solving() {
    for (claim, code) in [
        ("result", "E71"),
        ("result == 0x1_0000_0000", "E71"),
        ("result == y", "E70"),
        ("code(result) == 1", "E71"),
        ("published(x)", "E70"),
        ("acquire(x) == 0", "E70"),
        ("x==0 && 1", "E71"),
    ] {
        error(
            &format!("proc f(x:u32)->u32 uses[] ensures [{claim}] {{let y=x;return y;}}"),
            code,
        );
    }
    error(
        "proc f(c:receipt<u32,1>)->u32 uses[read(c),consume(c) on 0] ensures [c[0]==0] {consume c->0;}",
        "E38",
    );
}

#[test]
fn executable_logical_connectives_require_a_boolean_right_operand() {
    for op in ["&&", "||"] {
        let text =
            format!("proc f(a:u32,b:u32)->u32 uses[]{{if a==0 {op} b==0 {{return 1;}}return 0;}}");
        let ir = compile(&text, Target::Aarch64).unwrap().llvm_ir();
        assert_eq!(ir.matches("br i1").count(), 2);
        error(&text.replace(" b==0 ", " b "), "E12");
        let err = compile(&text.replace(" b==0 ", " "), Target::Aarch64)
            .err()
            .unwrap();
        assert_eq!(err.code, "E02");
        assert!(err.json("branch.aid").contains("boolean expression"));
    }
}

#[test]
fn logical_chains_keep_the_existing_expression_depth_limit() {
    for operator in ["&&", "||"] {
        let source = |n: usize, first: &str| {
            let chain = format!(" {operator} b").repeat(n);
            format!(
                "proc f(a:bool,b:bool)->bool uses[] {{if {first}{chain} {{return true;}}return false;}}"
            )
        };
        for (first, branches) in [("a", 128), ("b", 127)] {
            let ir = compile(&source(127, first), Target::Aarch64)
                .unwrap()
                .llvm_ir();
            assert_eq!(ir.matches("br i1").count(), branches);
            error(&source(128, first), "E90");
        }
    }
}

#[test]
fn nested_boolean_conditions_share_both_depth_budgets() {
    let depth = 127;
    for (open, close, op) in [
        ("if b {", "}return b;", " && b"),
        ("if b {return b;} else {", "}", " || b"),
        ("guard !b else {", "}return b;", " && b"),
    ] {
        // Keep the full branch count with two names and check the one saved
        // branch when the innermost operator uses exactly the same flag.
        for (first, branches) in [("a", depth * 2), ("b", depth * 2 - 1)] {
            let text = format!(
                "proc check_flag(b:bool)->bool uses[] ensures [result==b] {{let a=b;{}return {first}{};{}}}",
                open.repeat(depth),
                op.repeat(depth),
                close.repeat(depth),
            );
            let ir = compile(&text, Target::Aarch64).unwrap().llvm_ir();
            assert_eq!(ir.matches("br i1").count(), branches);
        }
    }
}

#[test]
fn decimal_choices_get_an_actionable_type_hint() {
    let src = "proc mix(t:f32,n:u32)->float uses[fp]{\nlet gain=when{n<2 -> 0.125;else -> -0.75;};\nreturn t*gain;}";
    assert!(
        compile(
            &src.replace("let gain=", "let gain:float="),
            Target::Aarch64
        )
        .is_ok()
    );
    for (variant, inferred) in [
        (src.to_owned(), true),
        (src.replace("let gain=", "let gain:double="), false),
        (src.replace("-0.75", "-1e-110"), false),
        (src.replace("0.125", "double(0.125)"), false),
        (src.replace("let gain=", "let mut gain="), false),
        (
            src.replace("when{n<2 -> 0.125;else -> -0.75;}", "0.125"),
            false,
        ),
    ] {
        let err = compile(&variant, Target::Aarch64).err().unwrap();
        assert_eq!((err.code, err.line, err.column), ("E55", 3, 10));
        if inferred {
            assert_eq!(err.notes[0].line, 2);
        }
        for output in [err.json("mix.aid"), err.text("mix.aid", &variant)] {
            assert_eq!(output.contains("let gain: float"), inferred);
            assert!(!output.contains("declared here"));
            assert!(!output.contains("code(value)"));
        }
    }
}

#[test]
fn diagnostic_span_notes_and_spelling_are_public() {
    let source =
        "record Event{count:u32;}\nproc f(v:Event)->u32 uses[read(v)]{\n\treturn v.coutn;\n}";
    let err = compile(source, Target::Aarch64).err().unwrap();
    assert_eq!(
        (err.code, err.line, err.column, err.end_column),
        ("E51", 3, 11, 16)
    );
    assert_eq!(err.replacement.as_deref(), Some("count"));
    assert_eq!(err.notes[0].line, 1);
    assert!(err.json("a\"b").contains(r#""file":"a\"b""#));
    assert!(err.text("f", source).contains("^^^^^"));
    let ambiguous = source
        .replace("count:u32;", "count:u32;counts:u32;")
        .replace("coutn", "countx");
    assert!(
        compile(&ambiguous, Target::Aarch64)
            .err()
            .unwrap()
            .replacement
            .is_none()
    );
}

#[test]
fn keep_going_collects_independent_errors_only() {
    let source = "proc a(q:slot<u32,1>)->u32 uses[publish(q) on 0]{publish q->0;}
                  proc good()->u32 uses[]{return 1;}
                  proc underflow()->u32 uses[]{return 0-1;}
                  proc a()->u32 uses[]{return 0;}";
    let errors = aidc::check_all(source, Target::Aarch64).err().unwrap();
    let codes: Vec<_> = errors.iter().map(|e| (e.code, e.line)).collect();
    assert_eq!(codes, [("E32", 1), ("E16", 3), ("E11", 4)]);
    assert_eq!(errors[2].notes[0].line, 1);
    let broken = aidc::check_all("proc f(", Target::Aarch64).err().unwrap();
    assert_eq!(broken.len(), 1);
    assert_eq!(broken[0].code, "E02");
    let good = aidc::check_all(IPC, Target::Aarch64).unwrap();
    assert_eq!(good.llvm_ir(), FROZEN);
}

#[test]
fn terminal_when_fallback_uses_the_same_ir_as_a_guard() {
    let subject = "proc choose(s:signal<u32>, a:signal<u32>, b:signal<u32>)->u32
        uses[acquire(s),acquire(a),acquire(b)]{let mut x:u32=0;";
    let select =
        "when(val n=acquire(s)){0->{x=42;}1->{let k=acquire(a);x=k;}else->return acquire(b);}";
    let guard = "let n=acquire(s);if n==0{x=42;}else{guard n==1 else return acquire(b);let k=acquire(a);x=k;}";
    let program = |body: &str| format!("{subject}{body}return x;}}");
    for target in [Target::Aarch64, Target::Riscv64, Target::X86_64] {
        let ir = compile(&program(select), target).unwrap().llvm_ir();
        assert_eq!(ir, compile(&program(guard), target).unwrap().llvm_ir());
        assert_eq!(ir.matches("load atomic").count(), 3);
    }
    error(&program(select).replace("return x;", "return k;"), "E13");
}

#[test]
fn history_operators_require_a_postcondition_and_a_signal() {
    let src = |text: &str| {
        format!(
            "proc f(s:signal<u32>)->u32 uses[acquire(s)] ensures [{text}] {{ return acquire(s); }}"
        )
    };
    error(&src("reads(missing)==1"), "E70");
    error(&src("observed(s,reads(s)==1)==0"), "E71");
    error(&src("observed(s,acquire(s))==0"), "E70");
    error(&src("before(s,0,missing,0)"), "E70");
    error(&src("before(s,reads(s)==1,s,0)"), "E71");
    error(&src("before(s,0,s)"), "E02");
    error(&src("before(s,0,s,0)==1"), "E71");
    error("fn g(x:u32)->u32 requires [before(x,0,x,0)] = x;", "E75");
    error(
        "proc f(s:signal<u32>)->u32 uses[] {return reads(s);}",
        "E70",
    );
    error("fn g(x:u32)->u32 requires [reads(x)==1] = x;", "E75");
    let deep = format!("{}missing{}==0", "observed(s,".repeat(119), ")".repeat(119));
    error(&src(&deep), "E70");
    let excessive = format!("{}0{}==0", "observed(s,".repeat(256), ")".repeat(256));
    error(&src(&excessive), "E90");
}

#[test]
fn retry_edges_are_original_predicates() {
    let sample = include_str!("../verification/sample.aid");
    let ir = compile(sample, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(ir.matches("load atomic").count(), 4);
    assert_eq!(ir.matches("icmp ugt").count(), 4);
    assert_eq!(ir.matches("br i1").count(), 4);
    assert_eq!(ir.matches("add i32").count(), 1);
    error(&sample.replace("x + 1", "acquire(s) + 1"), "E16");
    error(&sample.replace("x > 6", "x > 0xffff_ffff"), "E16");
    let src = "proc f(a:view<u32,4>,n:u32)->u32 uses[read(a)]{
        do limit 4 {} when n>=4 exhausted return n-4;
        return a[n];}";
    let ir = compile(src, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(ir.matches("icmp uge").count(), 4);
    assert_eq!(ir.matches("br i1").count(), 4);
    assert!(!ir.contains("phi i32"));
    error(&src.replace("n>=4", "n>=5"), "E24");
    error(&src.replace("n-4", "n-5"), "E16");
    let src = "value class Lane(val index:u32) in 0..4;
        proc f(s:signal<u32>)->u32 uses[acquire(s)]{
            let mut n:u32=0;
            do {n=acquire(s);} when n !is Lane limit 4 exhausted return 4;
            return n.index;}";
    let ir = compile(src, Target::Riscv64).unwrap().llvm_ir();
    assert_eq!(ir.matches("load atomic").count(), 4);
    assert_eq!(ir.matches("phi i32").count(), 1);
    error(
        &src.replace("return n.index;", "n=acquire(s);return n.index;"),
        "E91",
    );
    error(
        &src.replace("return n.index;", "return acquire(s).index;"),
        "E91",
    );
}

#[test]
fn nested_block_and_expression_budgets_are_independent() {
    let depth = 115;
    let src = format!(
        "proc f(x:u32)->u32 uses[]{{{}return {}x{};{}}}",
        "guard x!=0 else {".repeat(depth),
        "(".repeat(depth),
        ")".repeat(depth),
        "}return x;".repeat(depth)
    );
    compile(&src, Target::Aarch64).unwrap();
    // Both budgets can be spent in the same function on a debug test thread.
    let src = format!(
        "proc f(x:u32)->u32 uses[]{{{}return {}x;{}}}",
        "guard x!=0 else {".repeat(depth),
        "x | ".repeat(depth),
        "}return x;".repeat(depth)
    );
    assert_eq!(
        compile(&src, Target::Aarch64)
            .unwrap()
            .llvm_ir()
            .matches("or i32")
            .count(),
        depth
    );
}

#[test]
fn nested_signed_blocks_and_arithmetic_keep_both_depth_budgets() {
    let depth = 124;
    for (open, close) in [
        ("guard x!=0 else {", "}return x;"),
        ("if x==0 {", "}return x;"),
    ] {
        let src = format!(
            "proc exact(x:int)->i32 uses[] ensures [result==x] {{{}return {}x;{}}}",
            open.repeat(depth),
            "x | ".repeat(depth),
            close.repeat(depth),
        );
        let module = compile(&src, Target::Aarch64).unwrap();
        assert_eq!(module.llvm_ir().matches("or i32").count(), depth);
    }
}

#[test]
fn proof_walk_keeps_the_full_block_and_expression_budgets_on_either_edge() {
    // Both independent budgets end at 127. Do not rely on a larger test
    // thread stack or leave out the postcondition on the deeply nested path.
    for (open, close) in [
        ("if x==0 {", "}return x;"),
        ("if x==0 {return x;} else {", "}"),
        ("guard x!=0 else {", "}return x;"),
    ] {
        let nested = |blocks: usize, ops: usize| {
            format!(
                "proc edge(x:i32)->i32 uses[] ensures [result==x] {{{}return {}x;{}}}",
                open.repeat(blocks),
                "x | ".repeat(ops),
                close.repeat(blocks),
            )
        };
        let src = nested(127, 127);
        let module = compile(&src, Target::X86_64).unwrap();
        assert_eq!(module.llvm_ir().matches("or i32").count(), 127);
        assert_eq!(module.postconditions_smt2().unwrap().len(), 1);
        error(&nested(128, 127), "E90");
        error(&nested(127, 128), "E90");
    }
}

#[test]
fn floating_profile_and_deep_arithmetic() {
    let fp = "proc f(x:float)->f32 uses[fp]{return x*0.25+1.0;}";
    let normal = compile(fp, Target::Aarch64).unwrap().llvm_ir();
    assert!(normal.contains("fmul float") && normal.contains("fadd float"));
    assert!(!normal.contains("fast "));
    error(&fp.replace("[fp]", "[]"), "E18");
    error(&fp.replace("*0.25", "*%0.25"), "E12");
    let depth = 123;
    let src = format!(
        "proc f(x:double)->double uses[fp]{{{}return {}x;{}}}",
        "guard is_finite(x) else {".repeat(depth),
        "-".repeat(depth),
        "}return x;".repeat(depth)
    );
    let m = compile(&src, Target::Riscv64).unwrap();
    let ir = m.llvm_ir();
    assert_eq!(ir.matches("fneg double").count(), depth);
    assert!(ir.contains("!\"target-abi\", !\"lp64\""));
}

#[test]
fn explicit_offsets_and_address_domains() {
    let source = include_str!("../examples/systems/layout.aid");
    let ir = compile(source, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(ir.matches("store i32 0, ptr").count(), 10);
    error(&source.replace("at 16", "at 0"), "E57");
    error(&source.replace("at 32", "at 0xffff_ffff_ffff_ffff"), "E57");
    error(&source.replace("align = 64", "align = 3"), "E56");
    let off = "address Phys:u64; address Dma:u64; proc f(p:Phys,d:u64)->Phys uses[]{
        let q=offset_checked(p,d) else {return p;} return q;}";
    let ir = compile(off, Target::Aarch64).unwrap().llvm_ir();
    assert!(ir.contains("@llvm.uadd.with.overflow.i64"));
    error(&off.replace("return q;", "return raw(q);"), "E55");
    error(&off.replace("return q;", "return code(q);"), "E58");
    error(&off.replace("d:u64", "d:Dma"), "E55");
}

#[test]
fn private_functions_and_non_recursive_calls() {
    let source =
        "fn square(n:u32)->u32 = n *% n; proc f(n:u32)->u32 uses[]{return square(square(n));}";
    let m = compile(source, Target::Riscv64).unwrap();
    assert_eq!(m.symbols().collect::<Vec<_>>(), ["f"]);
    let ir = m.llvm_ir();
    assert!(ir.contains("define internal signext i32 @aid.fn.square(i32 signext %p0)"));
    assert_eq!(
        ir.matches("call signext i32 @aid.fn.square(i32 signext ")
            .count(),
        2
    );
    error(&source.replace("n *% n", "square(n)"), "E78");
    error(&source.replace("square(square(n))", "square()"), "E77");
    error(
        "proc f(n:u32)->u32 uses[] requires [n==1]{return n;}",
        "E75",
    );
    error("fn f(n:u32)->u32 requires [result>=0] = n;", "E75");
}

#[test]
fn loan_names_are_not_scalar_requirements() {
    let helper = |term: &str| {
        format!("fn f(v:loan view<u32,1>,x:u32)->u32 uses[read(v)] requires [{term}] = v[0];")
    };
    for term in ["v==0", "0==v", "x==0 && v<1"] {
        error(&helper(term), "E70");
    }
    error(&helper("v[1]==x"), "E24");
}

#[test]
fn call_limits_precede_proofs_and_survive_discarded_scopes() {
    let mut chain = String::from("fn f0()->u32=1;");
    for i in 1..=32 {
        chain.push_str(&format!("fn f{i}()->u32=f{}();", i - 1));
    }
    let caller = |body: &str| format!("{chain}proc g()->u32 uses[] {body}");
    compile(&caller("{return f31();}"), Target::Aarch64).unwrap();
    error(&caller("ensures [result==2] {return f32();}"), "E79");
    error(&caller("{for i in 0..0 {let x=f32();}return 0;}"), "E79");
}

#[test]
fn bounded_range_and_mutable_joins() {
    let source = "proc f(s:signal<u32>)->u32 uses[acquire(s)]{
        let mut k:u32=0; for i in 0..acquire(s) limit 4 {k+=1;} else return 9; return k;}";
    let ir = compile(source, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(ir.matches("load atomic").count(), 1);
    assert_eq!(ir.matches("phi i32").count(), 4);
    error(&source.replace(" limit 4", ""), "E80");
    error(&source.replace(" else return 9;", ""), "E83");
    error(&source.replace("let mut k", "let k"), "E82");
    error(&source.replace("limit 4", "limit 257"), "E80");
    error(
        "proc f()->u32 uses[]{for i in 0..0{let t=missing;} return 0;}",
        "E13",
    );
}

#[test]
fn value_class_evidence_is_path_local() {
    let source = "value class Lane(val id:u32) in 1..=4;
        proc f(x:u32)->u32 uses[]{guard x is Lane else return 9;return x.id;}";
    let text = compile(source, Target::Aarch64).unwrap().llvm_ir();
    assert!(text.contains("icmp ule i32 %v1, 3"));
    error(&source.replace("x is Lane", "x !is Lane"), "E91");
    error(&source.replace("x.id", "x.wrong"), "E91");
    error(
        "address Phys:u64;proc f(x:u64)->Phys uses[]{return Phys(x);}",
        "E91",
    );
}

#[test]
fn exhaustive_and_lazy_when() {
    let src = "enum Op:u32{A=0;B=4;C=8;}
    proc f(x:Op,s:signal<u32>)->u32 uses[acquire(s)]{
        return when(x){Op.A,Op.B -> acquire(s); Op.C->9;};}";
    let text = compile(src, Target::Aarch64).unwrap().llvm_ir();
    assert!(text.contains("phi i32"));
    assert_eq!(text.matches("load atomic").count(), 1);
    error(&src.replace("Op.A,", ""), "E92");
    error(&src.replace("Op.B ->", "Op.A ->"), "E92");
}

#[test]
fn distinct_module_names_and_private_implementation() {
    let source = "module a {pub fn inc(x:u32)->u32=x+%1;}
        module b {pub fn inc(x:u32)->u32=x+%2;}
        use a::inc as plus;
        proc test(x:u32)->u32 uses[]{return plus(b::inc(x));}";
    let module = compile(source, Target::Aarch64).unwrap();
    let ir = module.llvm_ir();
    assert_eq!(module.symbols().collect::<Vec<_>>(), ["test"]);
    assert!(ir.contains("call i32 @aid.fn.aidm_1_a_3_inc"));
    assert!(ir.contains("call i32 @aid.fn.aidm_1_b_3_inc"));
    error(&source.replacen("pub fn", "fn", 1), "E86");
    error(
        &source.replace("a::inc as plus", "missing::inc as plus"),
        "E85",
    );
    error(&source.replace("as plus", "as test"), "E87");
    error(&source.replace("b::inc(x)", "aidm_1_b_3_inc(x)"), "E89");
}

#[test]
fn move_and_borrows_preserve_identity() {
    let own = "record R{x:u32;}proc f(c:own R)->u32 uses[read(c),write(c)]{
        let current=move c;edit current as w{w.x=w.x+%1;} drop current;return 0;}";
    let text = compile(own, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(text.matches("store i32").count(), 1);
    error(&own.replace("drop current;", ""), "E96");
    error(&own.replace("edit current", "edit c"), "E94");
    error(&own.replace("w.x=w.x", "current.x=w.x"), "E95");
    error(&own.replace("edit current", "loan current"), "E95");
    error(
        &own.replace("drop current;", "drop current;drop current;"),
        "E94",
    );
    error(&own.replace("write(c)", ""), "E98");
    error(
        &own.replace("drop current;", "if current.x==0{drop current;}"),
        "E97",
    );
}

#[test]
fn retry_requires_a_limit_and_an_explicit_failure_path() {
    let source = "proc f(s:signal<u32>)->u32 uses[acquire(s)]{
        do {let sample=acquire(s);} when sample==0 limit 4 exhausted return 1;return 0;}";
    let ir = compile(source, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(ir.matches("load atomic").count(), 4);
    error(&source.replace("limit 4", "limit 0"), "E99");
    error(&source.replace("limit 4", ""), "E99");
    error(&source.replace("exhausted return 1;", ""), "E99");
    error(
        &source.replace("exhausted return 1;", "exhausted {}"),
        "E36",
    );
    error(&source.replace("return 0;", "return sample;"), "E13");
}

#[test]
fn simd_aliases_and_protected_protocol_calls_are_opt_in() {
    use aidc::compile_for_simd;
    let source = include_str!("../examples/systems/simd.aid");
    for target in [
        Target::Aarch64,
        Target::Riscv64,
        Target::X86_64,
        Target::Wasm32,
    ] {
        let baseline = compile(source, target).unwrap();
        let data = compile_for_simd(source, target).unwrap();
        assert_eq!(
            baseline.llvm_ir(),
            data.llvm_ir().replace("ptr noalias", "ptr")
        );
        assert_eq!(data.llvm_ir().matches("ptr noalias").count(), 2);
        assert!(
            data.llvm_ir()
                .contains("@mix8(ptr noalias %p0, ptr %p1, ptr %p2,")
        );
        let bad = source.replace("result == 8", "result == 9");
        assert_eq!(compile_for_simd(&bad, target).err().unwrap().code, "E72");
        let bad = source.replace("dst[i]", "dst[8]");
        assert_eq!(compile_for_simd(&bad, target).err().unwrap().code, "E24");
    }
    let endpoint = "module bus {
        fn bump(x:u32)->u32 = x +% 1;
        fn helper(x:u32)->u32 = bump(x);
        pub proc select(s:signal<u32>, d:edit view<u32,1>)->u32
            uses[acquire(s),read(d),write(d)] {
                d[0]=helper(acquire(s)); return 1;
            }
        pub proc scalar(x:u32)->u32 uses[]{return helper(x);}
    }";
    let module = compile_for_simd(endpoint, Target::Aarch64).unwrap();
    let raw = module.llvm_ir();
    assert_eq!(raw.matches("noimplicitfloat").count(), 3);
    assert!(!raw.contains("noalias"));
    assert_eq!(raw.matches("load atomic").count(), 1);
    assert_eq!(raw, module.llvm_ir_unfused());
}

#[test]
fn simd_raw_profiles_match_the_target() {
    let compiler = Path::new(env!("CARGO_BIN_EXE_aidc-rs"));
    for (target, profile) in [
        ("x86_64", "avx2"),
        ("x86_64", "sse2"),
        ("riscv64", "rvv"),
        ("wasm32", "simd128"),
        ("aarch64", "neon"),
    ] {
        let output = Command::new(compiler)
            .args([
                "raw",
                "--simd",
                profile,
                "examples/systems/simd.aid",
                "--target",
                target,
            ])
            .output()
            .unwrap();
        assert!(output.status.success());
        assert!(
            String::from_utf8(output.stdout)
                .unwrap()
                .contains("ptr noalias")
        );
    }
    for (action, option) in [
        ("raw", "--simd=avx2"),
        ("raw", "--simd=host"),
        ("check", "--simd"),
    ] {
        let output = Command::new(compiler)
            .args([action, option, "examples/systems/simd.aid"])
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
}

#[test]
fn compact_loops_keep_every_proof_and_peel_the_exact_tail() {
    use aidc::{CodegenOptions, LoopPolicy, compile_with_options};
    let text = include_str!("../examples/systems/loop_policy.aid");
    for target in [
        Target::Aarch64,
        Target::Riscv64,
        Target::X86_64,
        Target::Wasm32,
    ] {
        let options = CodegenOptions {
            loops: LoopPolicy::Unroll4,
            ..Default::default()
        };
        let baseline = compile(text, target).unwrap();
        let grouped = compile_with_options(text, target, options.clone()).unwrap();
        assert_eq!(
            baseline.postconditions_smt2().unwrap(),
            grouped.postconditions_smt2().unwrap()
        );
        let ir = grouped.llvm_ir();
        assert_eq!(ir.matches("load i32").count(), 7);
        assert_eq!(ir.matches("store i32").count(), 7);
        assert!(ir.contains("add i64 %lb1.i, 4"));
        assert!(ir.contains("icmp ult i64 %lb1.next, 29"));
        assert_eq!(ir.matches("!llvm.loop !").count(), 1);
        assert!(!ir.contains("alloca"));
        assert_eq!(ir, grouped.llvm_ir_unfused());
        for (original, mutated, code) in [
            ("1..32", "1..33", "E24"),
            ("out[30] ==", "out[30] !=", "E72"),
        ] {
            let bad = text.replace(original, mutated);
            assert_eq!(
                compile_with_options(&bad, target, options.clone())
                    .err()
                    .unwrap()
                    .code,
                code
            );
        }
    }
}

#[test]
fn local_loop_selection_and_retry_labels() {
    use aidc::{CodegenOptions, LoopPolicy, compile_with_options};
    let src = "proc f(s:signal<u32>,d:edit view<u32,32>)->u32 uses[acquire(s),read(d),write(d)]{
    for i in 0..4{store d[i]=i;}
    for j in 4..32{store d[j]=j;}
    do limit 12 { let x=acquire(s); } when x==0 exhausted return 9;
    return d[31];}";
    let mut options = CodegenOptions::default();
    options.loop_at.insert((3, 5), LoopPolicy::Unroll4);
    options.loop_at.insert((4, 5), LoopPolicy::Keep);
    let ir = compile_with_options(src, Target::Aarch64, options.clone())
        .unwrap()
        .llvm_ir();
    assert_eq!(ir.matches("store i32").count(), 8);
    assert_eq!(ir.matches("load atomic").count(), 1);
    assert_eq!(ir.matches("!llvm.loop !").count(), 2);
    assert_eq!(ir.matches("distinct !{").count(), 2);
    assert!(ir.contains("b6:\n  ret i32 9"));
    options.loop_at.insert((4, 6), LoopPolicy::Keep);
    assert!(compile_with_options(src, Target::Aarch64, options).is_err());
    let compiler = Path::new(env!("CARGO_BIN_EXE_aidc-rs"));
    for flags in [
        &["--loops=bad"][..],
        &["--loop-at=1:1=4"][..],
        &["--loop-at=15:5=keep", "--loop-at=15:5=4"][..],
    ] {
        let output = Command::new(compiler)
            .args(["raw", "examples/systems/simd.aid"])
            .args(flags)
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
}

#[test]
fn dynamic_groups_capture_once_and_retry_each_observation() {
    use aidc::{CodegenOptions, LoopPolicy, compile_with_options};
    let src = "proc f(s:signal<u64>,a:loan view<u32,32>)->u32 uses[acquire(s),read(a)]{
        let mut x:u32=0;
        for i in 3..acquire(s) limit 32{x+%=a[i];}else return 99;
        return x;
    }
    proc g(s:signal<u32>)->u32 uses[acquire(s)]{
        let mut n:u32=0;
        do limit 11 {n=acquire(s);} when n>6 exhausted return n;
        return n+1;
    }";
    let options = CodegenOptions {
        loops: LoopPolicy::Unroll4,
        ..Default::default()
    };
    let raw = compile_with_options(src, Target::Aarch64, options.clone())
        .unwrap()
        .llvm_ir();
    assert_eq!(raw.matches("load atomic i64").count(), 1);
    assert_eq!(raw.matches("load atomic i32").count(), 7);
    assert_eq!(raw.matches("load i32,").count(), 5);
    assert_eq!(raw.matches("!llvm.loop !").count(), 3);
    assert!(raw.contains("select i1"));
    assert!(raw.contains("llvm.loop.vectorize.enable"));
    assert!(
        raw.lines()
            .any(|line| line.contains("phi i32") && line.matches('[').count() == 7)
    );
    let bad = src.replace("return n+1;", "return acquire(s)+1;");
    assert_eq!(
        compile_with_options(&bad, Target::Aarch64, options)
            .err()
            .unwrap()
            .code,
        "E16"
    );
}

#[test]
fn compiler_constants_and_staged_fields_keep_their_own_copies() {
    use aidc::{CodegenOptions, LoopPolicy, compile_with_options};
    let src = "proc extract(a:u32)->u32 uses[]{
        let mut x:u32=0;
        for i in 0..16 {x+%=bits(a,i,4);} return x;
    }
    proc store_all(q:slot<u32,16>)->u32 uses[publish(q) on 0]{
        for i in 0..16 {stage q[i]=i;}publish q->0;
    }";
    let options = CodegenOptions {
        loops: LoopPolicy::Keep,
        ..Default::default()
    };
    let raw = compile_with_options(src, Target::Aarch64, options)
        .unwrap()
        .llvm_ir();
    assert_eq!(raw, compile(src, Target::Aarch64).unwrap().llvm_ir());
    assert_eq!(raw.matches("store i32").count(), 16);
    assert_eq!(raw.matches("store atomic").count(), 1);
}

#[test]
fn effectful_calls_prove_memory_versions_before_llvm() {
    let source = include_str!("../examples/systems/composition.aid");
    let checked = compile(source, Target::Aarch64).unwrap();
    assert_eq!(checked.call_obligations("advance"), Some((1, 0)));
    assert_eq!(checked.call_obligations("twice"), Some((1, 2)));
    assert_eq!(checked.call_obligations("step_pair"), Some((0, 1)));
    assert_eq!(checked.call_obligations("not_a_procedure"), None);
    let ir = checked.llvm_ir();
    assert_eq!(ir.matches("define internal ").count(), 2);
    assert_eq!(ir.matches("call i32 @aid.fn.advance").count(), 2);
    let no_requirement = source.replace("requires [s.iteration < 1000]", "");
    error(&no_requirement, "E16");
    error(
        &source.replace("s.iteration < 999]", "s.iteration <= 999]"),
        "E76",
    );
    error(&source.replace("s.tag == 4", "s.tag == 3"), "E72");
    error(&source.replace("twice(&mut state)", "twice(&state)"), "E77");
    let failed = compile(
        &source.replace("s.iteration < 999]", "s.iteration <= 999]"),
        Target::Aarch64,
    )
    .err()
    .unwrap()
    .counterexample
    .unwrap();
    assert_eq!(failed.inputs["s.iteration"], "999");
    assert_eq!(failed.call.unwrap().arguments["s.iteration"], "1000");
}

#[test]
fn pre_loop_addresses_survive_induction_only_with_a_stable_origin() {
    let src = include_str!("../examples/systems/page_capture.aid");
    let checked = compile(src, Target::Aarch64).unwrap();
    assert_eq!(checked.invariant_checks("place"), Some(4));
    assert_eq!(checked.call_obligations("capture"), Some((0, 2)));
    error(&src.replace("let k = base + i;", "let k = i;"), "E88");
    error(
        &src.replace("let page = tick & 15;", "let page = tick & 14;"),
        "E72",
    );
    error(
        &src.replace("let page = tick & 15;", "let page = tick & 31;"),
        "E76",
    );
    error(
        &src.replace("pages[k] = src[i];", "pages[k] = src[i]; pages[0] = 8;"),
        "E88",
    );
    error(
        &src.replace(
            "pages[k] = src[i];",
            "pages[k] = src[i]; if page > 0 {pages[0] = 8;}",
        ),
        "E72",
    );
}

#[test]
fn coordinate_requirements_are_checked_before_using_the_reduction() {
    let src = include_str!("../examples/arithmetic/components.aid");
    let checked = compile(src, Target::Aarch64).unwrap();
    assert_eq!(checked.call_obligations("norm2"), Some((0, 0)));
    assert_eq!(checked.call_obligations("displacement"), Some((2, 0)));
    assert_eq!(checked.call_obligations("distance_squared"), Some((0, 2)));
    let wrong = src.replace(
        "delta[1] = f32(b / 32) - f32(a / 32);",
        "delta[1] = delta[0];",
    );
    error(&wrong, "E76");
}

#[test]
fn exclusive_call_requires_disjoint_operands_and_preserves_no_stores() {
    let text = "internal proc move_value(x:loan view<u32,1>,y:edit view<u32,1>,n:u32)->u32
        uses[read(x),write(y)] ensures[result==n,n==0=>unwritten(y)]{
            if n==0 {return 0;} y[0]=x[0]; return n;
        }
        proc step(a:loan view<u32,1>,b:edit view<u32,1>,v:u32)->u32
        uses[read(a),read(b),write(b)] ensures[v==0=>unwritten(b)&&b[0]==old(b[0])]{
            return move_value(&a,&mut b,v);
        }";
    compile(text, Target::Wasm32).unwrap();
    error(&text.replace("&a,&mut b", "&b,&mut b"), "E95");
    error(&text.replace("write(b)", "read(b)"), "E23");
    error(&text.replace("read(b),write(b)", "read(b)"), "E21");
    error(&text.replace(",n==0=>unwritten(y)", ""), "E72");
    error(
        &text.replace("if n==0 {return 0;}", "if n==0 {y[0]=1;return 0;}"),
        "E72",
    );
}

#[test]
fn edit_block_tracks_each_field_and_previous_version() {
    let source = include_str!("../examples/systems/edit_blocks.aid");
    let program = compile(source, Target::Aarch64).unwrap();
    let ir = program.llvm_ir();
    assert!(ir.contains("getelementptr [32 x i8], ptr %p0, i32 5, i32 16"));
    error(
        &source.replace("dst[i].value +%=", "dst[i+1].value +%="),
        "E24",
    );
    error(&source.replace("value +%= 1", "value +%= 2"), "E72");
    error(
        &source.replace("active <= N else", "active <= 7 else"),
        "E76",
    );
    let shared = "record R{x:u32;y:u32;}
        fn after(a:loan view<R,2>)->u32 uses[read(a)] requires[a[1].y==7] = a[1].y;
        proc test(a:edit view<R,2>)->u32 uses[read(a),write(a)]{
            a[1].y=7;
            return after(&a);
        }";
    compile(shared, Target::Wasm32).unwrap();
    error(&shared.replace("a[1].y=7;", "a[1].x=7;"), "E76");
    error(
        &shared.replace("a[1].y=7;", "a[18446744073709551615].y=7;"),
        "E24",
    );
}

#[test]
fn conjugation_requires_every_row_and_column() {
    let source = include_str!("../examples/arithmetic/conjugate.aid");
    compile(source, Target::Wasm32).unwrap();
    let err = compile(
        &source.replace("for i in 0..64", "for i in 0..63"),
        Target::Wasm32,
    )
    .err()
    .unwrap();
    assert_eq!(err.code, "E72");
    assert_eq!(
        err.counterexample.unwrap().family,
        Some(("i".to_owned(), 63))
    );
    error(&source.replace("= -src[i].im;", "= src[i].im;"), "E72");
}

#[test]
fn nested_slice_failures_and_expressions_keep_both_depth_budgets() {
    let n = 124;
    let mut text =
        "proc deep(data:loan view<u32,2>,x:u32)->u32 uses[read(data)] ensures[result==result] {"
            .to_owned();
    for i in 0..n {
        text.push_str(&format!("let s{i}=slice(data,x,1) else {{"));
    }
    text.push_str(&format!("return {}x;", "x | ".repeat(n)));
    for i in (0..n).rev() {
        text.push_str(&format!("}}return s{i}[0];"));
    }
    text.push('}');
    let m = compile(&text, Target::Aarch64).unwrap();
    let ir = m.llvm_ir();
    assert_eq!(ir.matches("icmp ule i32").count(), n);
    assert_eq!(ir.matches("or i32").count(), n);
}

#[test]
fn subranges_are_bounded_on_success_and_cannot_escape() {
    let copy = include_str!("../examples/systems/slices.aid");
    for target in [Target::Aarch64, Target::Wasm32] {
        let ir = compile(copy, target).unwrap().llvm_ir();
        assert_eq!(ir.matches("icmp ule i64").count(), 1);
        assert!(ir.contains("getelementptr i32, ptr %p0, i64 %p1"));
        assert!(!ir.contains("add i64"));
    }
    error(
        &copy.replace("slice_mut(data, 2, 2)", "slice_mut(data, 1, 2)"),
        "E95",
    );
    error(
        &copy.replace("slice(src, offset, 2)", "slice(src, offset, 3)"),
        "E77",
    );
    error(
        &copy.replace(
            "return copy_pair(left, right);",
            "drop right;return copy_pair(left, right);",
        ),
        "E94",
    );
}

#[test]
fn buffer_coordinates_are_global_and_counterexamples_are_sparse() {
    let source = include_str!("../examples/arithmetic/spectrum.aid");
    for width in ["f32", "f64"] {
        let good = source.replace("f32", width);
        let ir = compile(&good, Target::Wasm32).unwrap().llvm_ir();
        assert_eq!(ir.matches("load ").count(), 2);
        let wrong = good.replace(
            "let first = (bin >> 6) << 6;",
            "let first:u32 = when {bin==511 -> 384;else -> (bin >> 6) << 6;};",
        );
        let failure = compile(&wrong, Target::Wasm32).err().unwrap();
        assert_eq!(failure.code, "E72");
        let model = failure.counterexample.unwrap();
        assert_eq!(model.inputs["bin"], "511");
        assert!(model.inputs.contains_key("spectrum[447].re"));
        assert!(model.inputs.contains_key("spectrum[511].re"));
    }
}

#[test]
fn buffer_size_does_not_unroll_the_solver_model() {
    let text = include_str!("../examples/systems/buffers.aid");
    for size in ["64", "36864", "65536", "536870911"] {
        let source = text.replace("36864", size);
        let m = compile(&source, Target::Aarch64).unwrap();
        for (_, query) in m.postconditions_smt2().unwrap() {
            assert!(query.len() < 10000 && !query.contains("Array") && !query.contains("forall"));
        }
    }
    error(&text.replace("36864", "536870912"), "E04");
    error(&text.replace("probe != index", "probe == index"), "E72");
    let mut body =
        "proc f(data:loan buffer<u32,8192>)->u32 uses[read(data)] ensures[result==0]{".to_owned();
    for i in 0..730 {
        body.push_str(&format!("let v{i}=data[{i}];"));
    }
    body.push_str("return 0;}");
    error(&body, "E81");
}

#[test]
fn float_cast_preprocessing_keeps_theory_obligations_and_models() {
    for source in ["f32", "f64"] {
        for dest in ["i32", "i64", "u32", "u64"] {
            let text = format!(
                "proc scaled(x:{source})->{dest} uses[fp]
                ensures[!fits_{dest}(x*2.0)=>result==0,
                        fits_{dest}(x*2.0)=>result=={dest}(x*2.0)] {{
                    let y:{dest}=fit(x*2.0) else return 0;
                    return y;
                }}"
            );
            let m = compile(&text, Target::Wasm32).unwrap();
            let query = &m.postconditions_smt2().unwrap()[0].1;
            assert_eq!(query.matches("sat-preprocess fail-if-undecided").count(), 2);
            for (bad, n) in [
                (text.replace("return 0;", "return 1;"), 1),
                (text.replace("return y;", "return y+%1;"), 2),
            ] {
                let err = compile(&bad, Target::Wasm32).err().unwrap();
                assert_eq!(err.code, "E72");
                let trace = err.counterexample.unwrap();
                assert_eq!(trace.condition, n);
                assert!(trace.inputs["x"].starts_with("0x"));
            }
        }
    }
}

#[test]
fn traversal_keeps_the_latch_and_checks_nonfinal_calls() {
    let source = include_str!("../examples/arithmetic/chunks.aid");
    for pages in [1, 8, 576, 65536] {
        let text = source.replace("36864", &(pages * 64).to_string());
        let m = compile(&text, Target::Wasm32).unwrap();
        let ir = m.llvm_ir();
        assert_eq!(ir.matches("call i32 @aid.fn.normalize").count(), 1);
        assert!(ir.contains(&format!("icmp ult i32 %wb1.next, {pages}")));
        let smt = &m.postconditions_smt2().unwrap()[1].1;
        assert!(smt.len() < 5000 && !smt.contains("Array") && !smt.contains("forall"));
    }
    error(&source.replace("36864", "36865"), "E80");
    error(&source.replace("36864", "4194368"), "E80");
    let bad = "fn accept(k:u32)->u32 requires [k != 17] = 0;
      proc scan(data:loan buffer<u32,36864>)->u32 uses[read(data)] {
        for k, part in chunks(data,64) {let rc=accept(k);}return 0;}";
    let denied = compile(bad, Target::Wasm32).err().unwrap();
    assert_eq!(denied.code, "E76");
    let trace = denied.counterexample.unwrap();
    assert_eq!(trace.call.unwrap().arguments["k"], "17");
}

#[test]
fn a_drop_before_an_out_of_band_store_widens_the_frame() {
    let src = include_str!("../examples/systems/chunks.aid");
    compile(src, Target::Aarch64).unwrap();
    let bad = src.replace(
        "block[lane] = page;\n        }",
        "block[lane] = page;\n        }\n        drop block;data[1535]=7;",
    );
    assert_ne!(src, bad);
    let fail = compile(&bad, Target::Aarch64).err().unwrap();
    assert_eq!(fail.code, "E72");
    assert_eq!(fail.counterexample.unwrap().condition, 3);
}

#[test]
fn nested_traversals_share_both_depth_budgets_with_slice_failures() {
    let n = 116;
    let mut text =
        "proc deep(data:loan buffer<u32,2>,x:u32)->u32 uses[read(data)] ensures[result==result] {"
            .to_owned();
    for i in 0..8 {
        text.push_str(&format!("for page{i} in chunks(data,1){{"));
    }
    for i in 0..n {
        text.push_str(&format!("let s{i}=slice(data,x,1) else {{"));
    }
    text.push_str(&format!("return {}x;", "x | ".repeat(124)));
    for _ in 1..n {
        text.push_str("}return 0;");
    }
    text.push('}');
    for _ in 0..8 {
        text.push('}');
    }
    text.push_str("return 0;}");
    let m = compile(&text, Target::Aarch64).unwrap();
    let ir = m.llvm_ir();
    assert_eq!(ir.matches("icmp ule i32").count(), n);
    assert_eq!(ir.matches("phi i32").count(), 8);
    assert_eq!(ir.matches("or i32").count(), 124);
}

#[test]
fn named_store_offsets_do_not_truncate_or_repeat_observations() {
    let source = include_str!("../examples/systems/indexed_write.aid");
    for target in [
        Target::Aarch64,
        Target::Riscv64,
        Target::X86_64,
        Target::Wasm32,
    ] {
        let ir = compile(source, target).unwrap().llvm_ir();
        assert_eq!(
            ir.matches("getelementptr [32 x i8], ptr %p0, i64 %p1")
                .count(),
            1
        );
        assert_eq!(ir.matches("getelementptr i8, ptr %v2, i32 16").count(), 1);
        assert_eq!(ir.matches("getelementptr i32, ptr %p0, i32 %p1").count(), 1);
        assert!(!ir.contains("trunc i64"));
    }
    error(
        &source.replace("at_index < 257 else", "at_index <= 257 else"),
        "E24",
    );
    error(&source.replace("value +%=", "value -%="), "E72");
    let events="proc set(d:edit buffer<u32,256>,s:signal<u32>)->u32 uses[acquire(s),read(d),write(d)] ensures[
        observed(s,0)<256 => reads(s)==2 && d[observed(s,0)]==observed(s,1),
        observed(s,0)>=256 => reads(s)==1 && unwritten(d)]{
        let k=acquire(s);guard k<256 else return 1;d[k]=acquire(s);return 0;}";
    let raw = compile(events, Target::Aarch64).unwrap().llvm_ir();
    assert_eq!(raw.matches("load atomic").count(), 2);
}

#[test]
fn joined_divisions_use_the_full_induction_queries() {
    let src = include_str!("../verification/arithmetic/induction_join.aid");
    let m = compile(src, Target::Aarch64).unwrap();
    let queries = m.postconditions_smt2().unwrap();
    let text = &queries[0].1;
    assert_eq!(
        text.matches("(check-sat-using (then simplify solve-eqs smt))")
            .count(),
        2
    );
    for token in ["(bvsdiv ", "(bvmul ", "(= coverage #x00000001)"] {
        assert!(text.contains(token));
    }
    for clause in ["i < 128", "i > 0", "1 / (128-i) <= 1"] {
        error(&src.replace("i <= 128", clause), "E88");
    }
    error(
        &src.replace(
            "uses [write(data)]",
            "uses [write(data)] ensures [result!=0]",
        ),
        "E72",
    );
}

#[test]
fn invariant_initialization_preservation_exit_and_no_vacuous_zero_trip() {
    for form in ["", " invariant[i<=1]"] {
        error(
            &format!("proc f()->u32 uses[]{{for i in 0..-1{form}{{}}return 0;}}"),
            "E80",
        );
    }
    let source = include_str!("../examples/systems/invariant.aid");
    for target in [
        Target::Aarch64,
        Target::Riscv64,
        Target::X86_64,
        Target::Wasm32,
    ] {
        let m = compile(source, target).unwrap();
        assert_eq!(m.invariant_checks("fill_prefix"), Some(10));
        assert_eq!(m.proof_queries("fill_prefix"), Some(16));
        assert!(m.llvm_ir().contains("add nuw i32"));
    }
    let text = "proc count(n:u32)->u32 uses[] ensures[n<=65536=>result==n]{
        let mut x:u32=0;
        for i in 0..n limit 65536 invariant[x==i]{x+=1;}else return 0;
        return x;}";
    compile(text, Target::Aarch64).unwrap();
    let wrong = text.replace("x+=1;", "if i!=65535{x+=1;}");
    let hit = compile(&wrong, Target::Aarch64).err().unwrap();
    assert_eq!(hit.code, "E88");
    assert_eq!(
        hit.counterexample.unwrap().invariant,
        Some(("invariant_step", 65535))
    );
    let weak = text.replace("x==i", "x<=i");
    error(&weak, "E72");
    let empty = "proc f()->u32 uses[]{for i in 0..0 invariant[i>0]{}return 0;}";
    let hit = compile(empty, Target::Aarch64).err().unwrap();
    assert_eq!(hit.code, "E88");
    assert_eq!(
        hit.counterexample.unwrap().invariant,
        Some(("invariant_base", 0))
    );
    let undefined = empty.replace("i>0", "1/i==0");
    let hit = compile(&undefined, Target::Aarch64).err().unwrap();
    assert_eq!(hit.counterexample.unwrap().cause, "undefined");
}

#[test]
fn single_arbitrary_position_is_shared_and_never_escapes_into_the_abi() {
    let source = include_str!("../examples/systems/copy_prefix.aid");
    let m = compile(source, Target::Wasm32).unwrap();
    let proofs = m.postconditions_smt2().unwrap();
    assert_eq!(proofs[0].1.matches("(declare-const ordinal ").count(), 1);
    assert!(!proofs[0].1.contains("forall"));
    assert!(!m.llvm_ir().contains("ordinal"));
    let bad = source.replace(
        "dst[i] = src[i];",
        "if i==65535{dst[i]=src[0];}else{dst[i]=src[i];}",
    );
    let hit = compile(&bad, Target::Wasm32).err().unwrap();
    assert_eq!(hit.code, "E88");
    let witness = hit.counterexample.unwrap();
    assert_eq!(witness.invariant, Some(("invariant_step", 65535)));
    assert_eq!(witness.family, Some(("j".to_owned(), 65535)));
    assert_ne!(witness.inputs["src[0]"], witness.inputs["src[65535]"]);
}

#[test]
fn prefix_is_lazy_and_cannot_be_negated_or_used_as_a_premise() {
    let source = include_str!("../examples/systems/observed_prefix.aid");
    let longer = source.replace("u32 = 4;", "u32 = 16;");
    let m = compile(&longer, Target::Aarch64).unwrap();
    let query = m.postconditions_smt2().unwrap();
    assert_eq!(query[0].1.matches("(check-sat-using qfbv)").count(), 4);
    let changed = longer.replace(
        "observed(ready, prior) == 0",
        "prior!=14 || observed(ready, prior)!=0",
    );
    let failure = compile(&changed, Target::Aarch64).err().unwrap();
    assert_eq!(failure.code, "E72");
    assert_eq!(
        failure.counterexample.unwrap().family,
        Some(("prior".into(), 14))
    );
    let m = compile(source, Target::Aarch64).unwrap();
    assert_eq!(m.llvm_ir().matches("load atomic").count(), 4);
    error(
        &source.replace("when current == 0", "when current != 0"),
        "E72",
    );
    for pred in [
        "!(all j in 0..4 limit 4 {j<1})",
        "(all j in 0..4 limit 4 {j<1})=>1==2",
        "(all j in 0..2 limit 2 {j==0})||(all k in 0..2 limit 2 {k==1})",
    ] {
        error(
            &format!("proc f()->u32 uses[] ensures[{pred}]{{return 0;}}"),
            "E70",
        );
    }
    let source = "proc f(n:u64)->u32 uses[] ensures[n==4294967296=>all j in 0..n limit 64 {j<64}]{return 1;}";
    let hit = compile(source, Target::Aarch64).err().unwrap();
    assert_eq!(hit.code, "E72");
    let failure = hit.counterexample.unwrap();
    assert_eq!(failure.family, None);
    assert_eq!(failure.cause, "undefined");
}
