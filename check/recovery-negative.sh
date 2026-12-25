#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R recovery "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/recovery:recovery"
}
mutate() {
    local file="$sandbox/recovery/src/lib.rt"
    sed "$1" recovery/src/lib.rt >"$file"
    if cmp -s "$file" recovery/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/pos != done/pos > done/' transition
mutate 's/linked && durable/linked/' transition
mutate 's/linked && durable/durable/' transition
mutate 's/after == done/after != done/' emission
mutate 's/msg == front/msg != front/' consumed
mutate 's/advance(sent, pos/advance(sent, sent/' consumed
mutate 's/!signatures \&\& proof/false/' observed
mutate 's/if marker { return 4; }/if marker { return 3; }/' observed
mutate 's/stage < 4/stage < 5/' resumed
mutate 's/if committed \&\& stage/if stage/' resumed
mutate 's/same && saved/saved/' staged
mutate 's/same && saved/same/' staged
mutate 's/a == 1 && same/a == 0 \&\& same/' released
mutate 's/same && synced/same/' released
cp recovery/src/lib.rt "$sandbox/recovery/src/"
build
echo 'PASS: recovery mutants rejected, original restored'
