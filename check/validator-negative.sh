#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R validator "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/validator:validator"
}
mutate() {
    local file="$sandbox/validator/src/lib.rt"
    sed "$1" validator/src/lib.rt >"$file"
    if cmp -s "$file" validator/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/if !same { return 2; }/if !same { return 0; }/' 'verdict|symmetric'
mutate 's/if through < slot { 1 }/if through < slot { 0 }/' verdict
mutate '/if phase == event/i\    if phase == 5 && event == 6 { return 6; }' 'release|transition'
cp validator/src/lib.rt "$sandbox/validator/src/"
build
echo 'PASS: vote, parent and release mutants rejected, original restored'
