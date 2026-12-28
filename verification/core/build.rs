//! Added only to the temporary copy of user/init.
fn main() {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rerun-if-changed=ipc.o");
    println!("cargo:rustc-link-arg-bin=aid-init={dir}/ipc.o");
}
