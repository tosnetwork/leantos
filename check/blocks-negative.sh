#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R blocks "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/blocks:blocks"
}
mutate() {
    local file="$sandbox/blocks/src/lib.rt"
    sed "$1" blocks/src/lib.rt >"$file"
    if cmp -s "$file" blocks/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/lt <= time/lt < time/' link
mutate 's/total + fee$/total + 0/' sum
mutate 's/(old, 0)/(post, 0)/' root
cp blocks/src/lib.rt "$sandbox/blocks/src/"
build
echo 'PASS: three block mutants rejected, original restored'
