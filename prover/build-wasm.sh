#!/bin/sh
# Builds the prover for browsers and Node into pkg/. It uses wasm threads, so std is rebuilt
# with atomics: needs wasm-pack and the rust-src component of the pinned nightly.
cd "$(dirname "$0")" && exec wasm-pack build --release --target web --no-opt --out-dir pkg . -- -Z build-std=panic_abort,std
