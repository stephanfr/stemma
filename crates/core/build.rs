fn main() -> Result<(), Box<dyn std::error::Error>> {
    let schemas =
        ["../../schema/core.proto", "../../schema/facts.proto", "../../schema/listing.proto"];
    schemas.iter().for_each(|schema| println!("cargo:rerun-if-changed={schema}"));
    let files = protox::compile(schemas, ["../../schema"])?;
    prost_build::Config::new().compile_fds(files)?;
    Ok(())
}
