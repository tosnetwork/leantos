#!/usr/bin/env bash
# Trusted Linux x86-64 build host. Supply a NEW directory outside the checkout.
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ $# == 1 && $(uname -sm) == "Linux x86_64" ]]
out=$(realpath -m "$1")
[[ "$out/" != "$PWD/"* ]]
mkdir "$out"
check/toolchain.sh >"$out/tools"
pin=$(git -C ../rattle rev-parse HEAD)
printf '%s\n' "$pin" >>"$out/tools"
# No changes to the toolchain checkout, including its built-in claims.
mkdir "$out/fork"
git -C ../rattle archive "$pin" | tar -xf - -C "$out/fork"
base="$out/fork/rattle/bootstrap/recheck"
cp check/backend/driver.{antt,crates,same} "$base/claims/"
(
    cd "$out/fork/antt"
    CARGO_TARGET_DIR="$out/build" cargo build --release --locked -j "${JOBS:-6}" --package antt-core --package antt
)
export ANTT="$out/build/release/antt" ANTT_CORE="$out/build/release/antt-core"
sha256sum "$ANTT" "$ANTT_CORE" >>"$out/tools"
bazel build --define checked=off //driver //quorum
b=$(realpath bazel-bin)
ext=$b/external/rattle+
caches=("$ext/bazel/checked_linux_logic")
for lib in core os access heap global alloc std; do
    caches+=("$ext/library/$lib/$lib".{contracts,theorem}.cache)
done
caches+=("$b/quorum/quorum".{contracts,theorem,typing}.cache "$b/driver/driver".{theorem,verdict}.cache)
test -s "$b/quorum/quorum.theorem"
test -s "$b/driver/driver.verdict"
cmp "$b/driver/driver" "$b/driver/driver.verdict"
manifest() {
    find -L driver quorum check/backend "${caches[@]}" -type f -print0 |
        LC_ALL=C sort -z | xargs -0 sha256sum
    sha256sum MODULE.bazel MODULE.bazel.lock .bazelrc .bazelversion "$b/quorum/quorum.theorem" \
        "$b/driver/driver" "$b/driver/driver.verdict"
}
manifest >"$out/inputs"
export WORK="$out/work" KERNEL=both JOBS="${JOBS:-6}"
"$base/recheck.sh" driver "$out/rechecked" "${caches[@]}" >"$out/recheck.log" 2>&1
manifest | cmp - "$out/inputs"
for kernel in new proved; do
    grep -Fx "kernel: $kernel" "$WORK/final.listing"
done
test "$(grep -c '^-- it rests on .*; axioms: none$' "$WORK/final.listing")" = 2
test ! -s "$WORK/stubs"
python3 check/compare.py --driver "$out/rechecked" >"$out/compare.log"
python3 check/backend/receipts.py "$out" "$b/driver/driver"
