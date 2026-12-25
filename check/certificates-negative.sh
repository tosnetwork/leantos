#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R certificates "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/certificates:certificates"
}
mutate() {
    local file="$sandbox/certificates/src/lib.rt"
    sed "$1" certificates/src/lib.rt >"$file"
    if cmp -s "$file" certificates/src/lib.rt || build >"$sandbox/log" 2>&1; then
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
mutate 's/i >= count/i > count/' decision
mutate 's/ || seen//' decision
mutate 's/ || weight == 0//' decision
mutate 's/weight > 6148914691236517205/weight >= 6148914691236517205/' decision
mutate 's/signed >= total/signed > total/' threshold
mutate 's/faulty < total/faulty <= total/' overlap
mutate 's/faulty + delayed <= slack/faulty + delayed < slack/' timely
cp certificates/src/lib.rt "$sandbox/certificates/src/"
build
echo 'PASS: seven certificate mutants rejected, original restored'
