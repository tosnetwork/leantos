#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R transfer "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/transfer:transfer"
}
mutate() {
    local file="$sandbox/transfer/src/lib.rt"
    sed "$1" transfer/src/lib.rt >"$file"
    if cmp -s "$file" transfer/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/if protected { base }/if protected { base + credit }/' paid
mutate 's/if b < debit/if b <= debit/' status
mutate 's/debit - fee, fee - mine/debit - fee, fee/' 'carry|conserve'
mutate 's/credit - gas < fee/credit - gas <= fee/' status
mutate 's/gas > available/gas >= available/' refusal
mutate 's/cell_price \/ 262144/cell_price \/ 65536/' 'ignored|aborted'
mutate 's/pool + fees + arrived/pool + fees/' collected
cp transfer/src/lib.rt "$sandbox/transfer/src/"
build
echo 'PASS: seven transfer mutants rejected, original restored'
