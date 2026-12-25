#!/usr/bin/env bash
# Build adapters from archived production trees in a fresh private directory.
set -euo pipefail
cd "$(dirname "$0")"
out=$(realpath -m "${1:?supply a new directory outside the repositories}")
jobs=${JOBS:-8}
mkdir "$out"
mkdir "$out"/{src,cpp-src,tools}
git -C "${FEE_TOS:?}" archive f076bc6d556836f1dab542f93fa8ddccad82867c | tar -C "$out/cpp-src" -xf -
git -C "${FEE_RTOS:?}" archive 44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc | tar -C "$out/src" -xf -
cp store.cpp "$out/cpp-src/leantos-store.cpp"
printf '\nadd_executable(leantos-store leantos-store.cpp)\ntarget_link_libraries(leantos-store PRIVATE tddb)\n' >> "$out/cpp-src/CMakeLists.txt"
cmake -S "$out/cpp-src" -B "$out/cpp" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER=/usr/bin/clang -DCMAKE_CXX_COMPILER=/usr/bin/clang++ -DTOS_ARCH=x86-64-v2
ninja -C "$out/cpp" -j "$jobs" leantos-store
mkdir -p "$out/src/rtos/storage/examples"
cp store.rs "$out/src/rtos/storage/examples/leantos-store.rs"
(cd "$out/src" && CARGO_TARGET_DIR="$out/target" CARGO_PROFILE_DEV_DEBUG=0 \
    cargo build -j "$jobs" --example leantos-store --locked --offline -p storage)
install -m755 "$out/cpp/leantos-store" "$out/tools/store-cpp"
install -m755 "$out/target/debug/examples/leantos-store" "$out/tools/store-rust"
sha256sum store.cpp store.rs "$out/tools"/store-*
