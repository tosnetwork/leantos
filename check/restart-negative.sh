#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R restart "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/restart:restart"
}
mutate() {
    local file="$sandbox/restart/src/lib.rt"
    sed "$1" restart/src/lib.rt >"$file"
    if cmp -s "$file" restart/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/if conflict/if !conflict/' decision
cp restart/src/lib.rt "$sandbox/restart/src/"
build
echo 'PASS: restart mutant rejected, original restored'
