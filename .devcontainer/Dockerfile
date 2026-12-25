# core: everything outside adapters/. No Clang or LLVM.
# dev:  core plus what the C++ adapter needs.
FROM mcr.microsoft.com/devcontainers/base:ubuntu-24.04 AS base
COPY tools/versions.env tools/install-tools.sh /opt/stemma/tools/
COPY rust-toolchain.toml /opt/stemma/
RUN /opt/stemma/tools/install-tools.sh base

FROM base AS protobuf
RUN /opt/stemma/tools/install-tools.sh protobuf

FROM base AS core
RUN /opt/stemma/tools/install-tools.sh postgres solvers
RUN /opt/stemma/tools/install-tools.sh rust
ENV RUSTUP_HOME=/usr/local/rustup CARGO_HOME=/usr/local/cargo \
    PATH=/usr/local/cargo/bin:/usr/lib/postgresql/18/bin:$PATH

FROM core AS dev
RUN /opt/stemma/tools/install-tools.sh cpp release
RUN /opt/stemma/tools/install-tools.sh browser
COPY --from=protobuf /opt/protobuf /opt/protobuf
ENV PATH=/opt/protobuf/bin:/usr/lib/llvm-23/bin:$PATH \
    CMAKE_PREFIX_PATH=/opt/protobuf:/usr/lib/llvm-23
