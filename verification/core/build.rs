//! Added only to the temporary copy of user/init.
fn main() {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let live = std::path::Path::new("src/aid_live.rs").exists();
    for name in ["ipc", "notify", "completion", "queue", "memory"] {
        if live || name == "ipc" {
            println!("cargo:rerun-if-changed={name}.o");
            println!("cargo:rustc-link-arg-bin=aid-init={dir}/{name}.o");
        }
    }
}
