#!/usr/bin/env bash
# Use fresh source archives. The adapters never run as a network service.
set -euo pipefail
cd "$(dirname "$0")"
out=$(realpath -m "${1:?supply a fresh directory outside the checkouts}")
jobs=${JOBS:-2}
mkdir "$out"
mkdir "$out"/{tos,rtos,readers}
git -C "${FEE_TOS:?}" archive f076bc6d556836f1dab542f93fa8ddccad82867c | tar -C "$out/tos" -xf -
git -C "${FEE_RTOS:?}" archive bb4349ba51d46784bbb4e040598f987956dfd2a2 | tar -C "$out/rtos" -xf -
cp reader.cpp "$out/tos/leantos-reader.cpp"
printf '\nadd_executable(leantos-reader leantos-reader.cpp)\ntarget_link_libraries(leantos-reader PRIVATE tos_crypto)\n' >>"$out/tos/CMakeLists.txt"
cmake -S "$out/tos" -B "$out/build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER=/usr/bin/clang -DCMAKE_CXX_COMPILER=/usr/bin/clang++ -DTOS_ARCH=x86-64-v2
ninja -C "$out/build" -j "$jobs" leantos-reader
mkdir -p "$out/rtos/block/src/bin"
cp reader.rs "$out/rtos/block/src/bin/leantos-reader.rs"
(cd "$out/rtos" && CARGO_TARGET_DIR="$out/target" CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 \
    cargo build -j "$jobs" --locked --offline -p rtos_block --bin leantos-reader)
install -m755 "$out/build/leantos-reader" "$out/readers/reader-cpp"
install -m755 "$out/target/debug/leantos-reader" "$out/readers/reader-rust"
sha256sum reader.cpp reader.rs "$out"/readers/*
