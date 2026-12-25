#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R fees "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/fees:fees"
}
mutate() {
    local file="$sandbox/fees/src/lib.rt"
    sed "$1" fees/src/lib.rt >"$file"
    if cmp -s "$file" fees/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's|(x - 1) / 65536 + 1|x / 65536|' exact
mutate 's|fraction as u128 / 65536|fraction as u128 / 65537|' exact
mutate 's|+ lump as u128|+ 0|' total_fee
mutate 's|let units = used - limit;|let units = used;|' total_fee
mutate 's|+ owed as u128|+ 0|' total_fee
mutate 's|{ 18446744073709551616 } else|{ 0 } else|' 'overflow|capped'
cp fees/src/lib.rt "$sandbox/fees/src/"
build
echo 'PASS: fee rounding, split, lump, flat limit, debt and overflow mutants rejected, original restored'
