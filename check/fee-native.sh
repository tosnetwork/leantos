#!/usr/bin/env bash
# Build both production fee-table targets from clean, pinned sibling checkouts.
set -euo pipefail
cd "$(dirname "$0")/.."
tos=$(realpath "${FEE_TOS:-../tos}")
rtos=$(realpath "${FEE_RTOS:-../rtos}")
out=$(realpath -m "${FEE_BUILD:?set FEE_BUILD to a private build directory outside the repositories}")
check_source() {
    test "$(git -C "$1" rev-parse HEAD)" = "$2"
    test -z "$(git -C "$1" status --porcelain)"
    echo "$2 $1"
}
check_source "$tos" f076bc6d556836f1dab542f93fa8ddccad82867c
check_source "$rtos" 44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc
cmp "$tos/formal/vectors/fees.txt" "$rtos/formal/vectors/fees.txt"
echo "fdd5cd5c6d95acaf0314aed49c8038604e00e8e72d5d39365ca881b3e9fa02fe  $tos/formal/vectors/fees.txt" | sha256sum -c -
mkdir -p "$out"
cmake -S "$tos" -B "$out/cpp" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER=/usr/bin/clang -DCMAKE_CXX_COMPILER=/usr/bin/clang++ -DTOS_ARCH=x86-64-v2
ninja -j "${JOBS:-8}" -C "$out/cpp" test-fee-table
"$out/cpp/crypto/test-fee-table" | tee "$out/cpp.log"
for row in 'forward: 702 rows' 'gas: 105 rows' 'rent: 175 rows'; do grep -Fx "$row" "$out/cpp.log"; done
(cd "$rtos" && CARGO_TARGET_DIR="$out/rust" cargo test -j "${JOBS:-8}" --release --locked -p rtos_block --lib fees_match_the_proved_rules) | tee "$out/rust.log"
grep -E '^test .*fees_match_the_proved_rules \.\.\. ok$' "$out/rust.log"
echo "PASS: native fee table"
