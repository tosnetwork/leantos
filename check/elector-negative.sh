#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R elector "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/elector:elector"
}
mutate() {
    local file="$sandbox/elector/src/lib.rt"
    sed "$1" elector/src/lib.rt >"$file"
    if cmp -s "$file" elector/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/ta < tb/ta <= tb/' order
mutate 's/two > one/two >= one/' size
mutate 's/clock < at/clock <= at/' maturity
cp elector/src/lib.rt "$sandbox/elector/src/"
build
echo 'PASS: elector mutants rejected, original restored'
