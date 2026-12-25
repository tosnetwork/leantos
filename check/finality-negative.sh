#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R finality "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/finality:finality"
}
mutate() {
    local file="$sandbox/finality/src/lib.rt"
    sed "$1" finality/src/lib.rt >"$file"
    if cmp -s "$file" finality/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/!notarized/notarized/' guard
cp finality/src/lib.rt "$sandbox/finality/src/"
build
echo 'PASS: finality mutant rejected, original restored'
