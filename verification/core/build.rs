//! Added only to the temporary copy of user/init.
fn main() {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let live = std::path::Path::new("src/aid_live.rs").exists();
    println!("cargo:rustc-check-cfg=cfg(aid_fixed_eight)");
    println!("cargo:rustc-check-cfg=cfg(aid_modular)");
    if live && std::path::Path::new("src/aid_live/observe.rs").exists() {
        println!("cargo:rustc-cfg=aid_modular");
        println!("cargo:rerun-if-changed=observe.o");
        println!("cargo:rustc-link-arg-bin=aid-init={dir}/observe.o");
    }
    if live && std::path::Path::new("src/aid_live/access8.rs").exists() {
        println!("cargo:rustc-cfg=aid_fixed_eight");
        println!("cargo:rerun-if-changed=access8.o");
        println!("cargo:rustc-link-arg-bin=aid-init={dir}/access8.o");
    }
    for name in ["ipc", "notify", "completion", "queue", "memory"] {
        if live || name == "ipc" {
            println!("cargo:rerun-if-changed={name}.o");
            println!("cargo:rustc-link-arg-bin=aid-init={dir}/{name}.o");
        }
    }
}
