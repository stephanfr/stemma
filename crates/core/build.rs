fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("cargo:rerun-if-changed=../../schema/core.proto");
    let files = protox::compile(["../../schema/core.proto"], ["../../schema"])?;
    prost_build::Config::new().compile_fds(files)?;
    Ok(())
}
