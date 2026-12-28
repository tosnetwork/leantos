#!/usr/bin/env bash
# Run only on a trusted coordinator for an independently approved commit.
# The default is local. Publish only aggregate commit statuses on explicit request.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -lt 2 || $# -gt 3 || ! $1 =~ ^[0-9a-f]{40}$ || ( $# == 3 && $3 != --publish ) ]]; then
    echo 'usage: check/ci-full.sh APPROVED_SHA NEW_EVIDENCE_DIRECTORY [--publish]' >&2
    exit 2
fi
sha=$1
out=$(realpath -m "$2")
publish=${3:-}
[[ "$(git rev-parse HEAD)" == "$sha" ]]
git diff --quiet HEAD --
mkdir "$out"
status() {
    local state=$1 context=$2 description=$3
    echo "$state $context $description"
    if [[ "$publish" == --publish ]]; then
        gh api "repos/tosnetwork/leantos/statuses/$sha" --method POST --silent \
          -f "context=leantos/$context" -f "state=$state" -f "description=$description"
    fi
}
fail() {
    local rc=$?
    trap - EXIT
    if (( rc != 0 )); then
        status failure full "Incomplete verification at $stage"
    fi
    exit "$rc"
}
stage=setup
trap fail EXIT
status pending full 'Proof and replay checks in progress'
for key in FEE_BUILD FEE_TOS FEE_RTOS POOL_SOURCE TRANSFER_EMULATOR TRANSFER_CLI TRANSFER_EXECUTOR BLOCK_EXPORT BLOCK_RUST RESTART_TOOLS RECOVERY_TOOLS ELECTOR_VM CODEC_TOOLS LEANTOS_MAIN_TOOLS; do
    [[ -n ${!key:-} ]] || { echo "Missing $key" >&2; exit 1; }
done
for cmd in lean bazel esbmc cargo-kani kani uv; do command -v "$cmd"; done
mkdir "$out/leantos"
for repo in tos rtos rattle; do
    ln -s "$(realpath "../$repo")" "$out/$repo"
done
git archive "$sha" | tar -xf - -C "$out/leantos"
git rev-parse "$sha" "$sha^{tree}" >"$out/revision"
export BLOCK_LOG="$out/block" PAYMENTS_LOG="$out/payments.jsonl" ADMISSION_LOG="$out/admission.jsonl" POOL_LOG="$out/pool.jsonl" TRANSFER_LOG="$out/transfer" QUORUM_NATIVE=1
for repo in tos rtos; do
    git -C "$out/$repo" rev-parse origin/main >>"$out/revision"
done
stage=lean
(cd "$out/leantos" && sha256sum -c check/finality/driver.sha256)
(cd "$out/leantos" && python3 check/ci-lean.py --byte-antt) >"$out/lean.log" 2>&1
grep -Fx 'Lean summary 187 modules 6312 theorems' "$out/lean.log"
test "$(grep -Fxc 'PASS four byte conversion AnTT maps, seven Lean reports, four joint mutations' "$out/lean.log")" = 1
status success lean '6312 Lean theorems across fourteen rounds'
stage=suite
(cd "$out/leantos" && /usr/bin/time -v ./check/verify.sh --main) >"$out/suite.log" 2>&1
for repo in tos rtos; do
    git -C "$out/$repo" rev-parse origin/main
done >"$out/tips"
tail -n2 "$out/revision" | cmp - "$out/tips"
stage=controls
(cd "$out/leantos" && python3 check/pool-controls.py) >"$out/controls.log" 2>&1
stage=evidence
python3 "$out/leantos/check/full_evidence.py" "$out" | tee "$out/manifest"
sha256sum "$out/revision" "$out/lean.log" >>"$out/manifest"
digest=$(sha256sum "$out/manifest" | cut -c1-16)
status success proofs "Rattle, AnTT and symbolic threshold checks passed ($digest)"
status success native "C++ and Rust including fresh native execution passed ($digest)"
status success controls "Mutations and comparator controls passed ($digest)"
status success full "Fourteen rounds verified on approved tree ($digest)"
