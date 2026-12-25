#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R cells "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/cells:cells"
}
mutate() {
    local file="$sandbox/cells/src/lib.rt"
    sed "$1" cells/src/lib.rt >"$file"
    if cmp -s "$file" cells/src/lib.rt || build >"$sandbox/log" 2>&1; then
        echo "Missing or accepted mutant: $1" >&2
        exit 1
    fi
    grep -E "^[[:space:]]*goal returns[-a-z0-9]*-clause-($2)," "$sandbox/log" || {
        cat "$sandbox/log" >&2
        exit 1
    }
    echo "Rejected $1"
}
build
mutate 's/refs + 8/refs + 7/' flags
mutate 's/target <= index/target < index/' forward
mutate 's/remaining <= total/remaining < total/' bounds
mutate 's/^    high [*] 256 + byte/    high * 255 + byte/' encoded
mutate 's/as u64 == offset/as u64 <= offset/' matches
mutate 's/uses > 1/uses > 0/' entry
mutate 's/cache_entry(end, uses) == stored/cache_entry(end, uses) <= stored/' exact
mutate 's/if n == 1 { 1 } else { 0 }/if n == 2 { 1 } else { 0 }/' admitted
mutate 's/bits == 264/bits <= 264/' shape
mutate 's/bits == 280/bits == 288/' shape
mutate '/bits == 552/s/refs == 2/refs == 1/' shape
mutate 's/stored != observed/stored < observed/' agrees
mutate 's/depth != expected/depth > expected/' agrees
mutate 's/^    tag + 16$/    tag + 15/' marked
mutate 's/index as u64 [*] 34/index as u64 * 32/' slot
mutate 's/if value == first { last } else { 0 }/if value == first { 0 } else { last }/' reverse
mutate 's/if value == first { last } else { 0 }/if value == first { 1 } else { 0 }/' reverse
mutate 's/^    label [*] 6 + first [*] 3 + tail$/    first * 3 + tail/' packed
mutate 's/^    label [*] 6 + first [*] 3 + tail$/    label * 6 + tail * 2 + first/' packed
mutate 's/^    label [*] 6 + first [*] 3 + tail$/    label * 6 + first * 3/' packed
mutate '/pub fn chain_cut/,/^}/s/a >= 64/a >= 66/' cut
mutate '/pub fn chain_cut/,/^}/s/a + b > 63/a + b > 62/' cut
mutate '/pub fn chain_cut/,/^}/s/a - 64/a - 63/' cut
mutate '/pub fn depth_step/,/^}/s/parent >= 1024/parent >= 1023/' height
mutate '/pub fn depth_step/,/^}/s/parent + 1/parent + 0/' height
mutate '/pub fn depth_step/,/^}/s/next > prior/next < prior/' height
mutate '/pub fn payload_bits/,/^}/s/d % 2 == 0/d % 2 != 0/' payload
mutate '/pub fn payload_bits/,/^}/s/base + 7/base + 6/' payload
mutate '/pub fn payload_bits/,/^}/s/last % 128/last % 64/' payload
mutate '/pub fn payload_bits/,/^}/s/else { 1024 }/else { 1023 }/' payload
cp cells/src/lib.rt "$sandbox/cells/src/"
build
echo 'PASS: cells mutants rejected, original restored'
