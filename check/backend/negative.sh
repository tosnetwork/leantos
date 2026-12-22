#!/usr/bin/env bash
# Strengthen the default driver guarantee in an isolated overlay.
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ $# == 1 ]]
out=$(realpath "$1")
test -s "$out/receipt.json"
sha256sum --check --strict --quiet "$out/inputs"
check/toolchain.sh >/dev/null
dir="$out/negative"
mkdir "$dir"
git -C ../rattle archive HEAD | tar -xf - -C "$dir"
base="$dir/rattle/bootstrap/recheck"
cp check/backend/driver.{antt,crates,same} "$base/claims/"
sed -i 's/use true$/use true, false/;s/may_panic = true/may_panic = false/' "$base/claims/driver.antt"
grep -q 'may_panic = false' "$base/claims/driver.antt"
export ANTT="$out/build/release/antt" ANTT_CORE="$out/build/release/antt-core"
export WORK="$dir/work" KERNEL=both JOBS="${JOBS:-6}"
b=$(realpath bazel-bin)
ext=$b/external/rattle+
caches=("$ext/bazel/checked_linux_logic")
for lib in core os access heap global alloc std; do
    caches+=("$ext/library/$lib/$lib".{contracts,theorem}.cache)
done
caches+=("$b/quorum/quorum".{contracts,theorem,typing}.cache "$b/driver/driver".{theorem,verdict}.cache)
if "$base/recheck.sh" driver - "${caches[@]}" >"$dir/recheck.log" 2>&1; then
    echo "unexpected proof of a stronger claim" >&2
    exit 1
fi
grep -F 'TypeMismatch: in the check of `Final.theorem`' "$dir/recheck.log"
sha256sum --check --strict --quiet "$out/inputs"
echo "PASS the default driver theorem does not establish panic freedom"
