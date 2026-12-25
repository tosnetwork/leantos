#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R pool "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/pool:pool"
}
mutate() {
    local file="$sandbox/pool/src/lib.rt"
    sed "$1" pool/src/lib.rt >"$file"
    if cmp -s "$file" pool/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/ || a == b//' unique
mutate 's/ - carry$/ - 0/' flow
mutate 's/!eligible || //' 'decision|eligible_only'
mutate 's/debt -= amount + fee/debt -= amount/' 'debit|liability'
mutate 's/ids += 2/ids += 1/' spent
mutate 's/held -= 1/held -= 0/' 'reserved|decision|capacity'
mutate 's/if amount > fee/if amount >= fee/' 'append|decision'
mutate 's/if p == 2 /if p == 1 /' 'step'
cp pool/src/lib.rt "$sandbox/pool/src/"
build
echo 'PASS: eight pool mutants rejected, original restored'
