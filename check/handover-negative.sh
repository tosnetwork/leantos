#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R handover "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/handover:handover"
}
mutate() {
    local file="$sandbox/handover/src/lib.rt"
    sed "$1" handover/src/lib.rt >"$file"
    if cmp -s "$file" handover/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/weights != version/weights == version/' boundary
mutate 's/<= timeout/< timeout/' timing
cp handover/src/lib.rt "$sandbox/handover/src/"
build
echo 'PASS: handover mutants rejected, original restored'
