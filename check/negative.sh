#!/usr/bin/env bash
# Keep the original library untouched. Prove a copy, mutate it, then restore it.
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R quorum "$sandbox/"
target="//$sandbox/quorum:quorum"
build() {
    bazel build --define checked=off --color=no "$target"
}
build
file="$sandbox/quorum/src/lib.rt"
sed -i 's/^    total - total \/ 3$/    total \/ 3/' "$file"
grep -qx '    total / 3' "$file"
if build >"$sandbox/rejected.log" 2>&1; then
    echo 'Mutant was accepted' >&2
    exit 1
fi
cat "$sandbox/rejected.log"
grep -Eq "^[[:space:]]*goal returns-clause-(reached|reference)," "$sandbox/rejected.log" || {
    echo 'Missing functional postcondition diagnostic' >&2
    exit 1
}
cp quorum/src/lib.rt "$file"
build
echo 'PASS: original accepted, t/3 rejected on postcondition, original restored'
