#!/usr/bin/env bash
# Build the native clients' existing offline startup fixtures in fresh archives.
set -euo pipefail
cd "$(dirname "$0")"
out=$(realpath -m "${1:?supply a new directory outside the repositories}")
jobs=${JOBS:-4}
mkdir "$out"
mkdir "$out"/{src,cpp-src,tools}
git -C "${FEE_TOS:?}" archive f076bc6d556836f1dab542f93fa8ddccad82867c | tar -C "$out/cpp-src" -xf -
git -C "${FEE_RTOS:?}" archive 44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc | tar -C "$out/src" -xf -
cmake -S "$out/cpp-src" -B "$out/cpp" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER=/usr/bin/clang -DCMAKE_CXX_COMPILER=/usr/bin/clang++ -DTOS_ARCH=x86-64-v2 \
    -DCMAKE_EXE_LINKER_FLAGS=-fuse-ld=/usr/bin/ld.lld
ninja -C "$out/cpp" -j "$jobs" test-n5-manager-db-fixture test-c04-real-state-proof
install -m755 "$out/cpp/test-n5-manager-db-fixture" "$out/tools/manager"
install -m755 "$out/cpp/test-c04-real-state-proof" "$out/tools/cold"
install -m644 "$out/cpp-src/test/pq-native/data/c04-pq-genesis.boc" "$out/tools/genesis.boc"
(
    cd "$out/src"
    export CARGO_TARGET_DIR="$out/target" CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
    cargo test -p rtos --lib --no-run --locked --offline -j "$jobs" \
        --message-format=json-render-diagnostics >"$out/artifacts.jsonl"
    cargo build -p rtos --bin rtos --locked --offline -j "$jobs"
    cargo build -p rtos --example validate_conformance --locked --offline -j "$jobs"
)
test_binary=$(python3 - "$out/artifacts.jsonl" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    (test,) = (
        row["executable"] for row in map(json.loads, f)
        if row.get("reason") == "compiler-artifact" and row.get("executable")
        and row["target"]["name"] == "rtos" and row["profile"]["test"]
    )
print(test)
PY
)
install -m644 "$out/src/rtos/src/tests/static"/{b571525,ss571525} "$out/tools/"
install -m755 "$test_binary" "$out/tools/node-tests"
install -m755 "$out/target/debug/examples/validate_conformance" "$out/tools/validate_conformance"
install -m755 "$out/target/debug/rtos" "$out/tools/rtos"
install -m755 "${RECOVERY_TOOLS:?build the storage adapters first}"/store-{cpp,rust} "$out/tools/"
sha256sum "$out/tools"/*
