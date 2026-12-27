#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ $# == 1 && "$1" != --main ]]; then
    echo "usage: $0 [--main]" >&2; exit 2
fi
check/toolchain.sh
python3 check/map_catalog.py
check/antt.sh
bazel build --define checked=off --profile=bazel-quorum-profile.gz //quorum //driver
test -s bazel-bin/quorum/quorum.theorem
test -s bazel-bin/driver/driver.verdict
cmp bazel-bin/driver/driver.verdict bazel-bin/driver/driver
sha256sum bazel-bin/quorum/quorum.theorem bazel-bin/driver/driver
check/negative.sh
python3 check/compare.py "$@"
python3 check/bridge.py "$@"
python3 check/decision_map.py
if [[ "${QUORUM_NATIVE:-0}" == 1 ]]; then
    python3 check/bridge_native.py "$@"
else
    echo 'SKIPPED ESBMC and Kani threshold proofs (see BRIDGE.md)'
fi
check/antt.sh certificates
bazel build --define checked=off //certificates //certificates_replay
test -s bazel-bin/certificates/certificates.theorem
test -s bazel-bin/certificates_replay/certificates_replay.verdict
cmp bazel-bin/certificates_replay/certificates_replay.verdict bazel-bin/certificates_replay/certificates_replay
sha256sum bazel-bin/certificates/certificates.theorem bazel-bin/certificates_replay/certificates_replay
check/certificates-negative.sh
python3 check/round6.py "$@"
check/antt.sh pool
bazel build --define checked=off //payments
test -s bazel-bin/payments/payments.verdict
cmp bazel-bin/payments/payments.verdict bazel-bin/payments/payments
sha256sum bazel-bin/payments/payments
bazel build --define checked=off //pool //pool_replay
test -s bazel-bin/pool/pool.theorem
test -s bazel-bin/pool_replay/pool_replay.verdict
cmp bazel-bin/pool_replay/pool_replay.verdict bazel-bin/pool_replay/pool_replay
sha256sum bazel-bin/pool/pool.theorem bazel-bin/pool_replay/pool_replay
check/pool-negative.sh
python3 check/round5.py "$@"
check/antt.sh validator
bazel build --define checked=off //validator //replay
test -s bazel-bin/validator/validator.theorem
test -s bazel-bin/replay/replay.verdict
cmp bazel-bin/replay/replay.verdict bazel-bin/replay/replay
sha256sum bazel-bin/validator/validator.theorem bazel-bin/replay/replay
check/validator-negative.sh
python3 check/round2.py "$@"
check/antt.sh fees
bazel build --define checked=off //fees //fee_replay
test -s bazel-bin/fees/fees.theorem
test -s bazel-bin/fee_replay/fee_replay.verdict
cmp bazel-bin/fee_replay/fee_replay.verdict bazel-bin/fee_replay/fee_replay
sha256sum bazel-bin/fees/fees.theorem bazel-bin/fee_replay/fee_replay
check/fee-negative.sh
python3 check/round3.py "$@"
if [[ -n "${FEE_BUILD:-}" ]]; then
    check/fee-native.sh
else
    echo 'SKIPPED native fee builds (set FEE_BUILD as documented in FEES.md)'
fi
check/antt.sh transfer
bazel build --define checked=off //transfer //transfer_replay
test -s bazel-bin/transfer/transfer.theorem
test -s bazel-bin/transfer_replay/transfer_replay.verdict
cmp bazel-bin/transfer_replay/transfer_replay.verdict bazel-bin/transfer_replay/transfer_replay
sha256sum bazel-bin/transfer/transfer.theorem bazel-bin/transfer_replay/transfer_replay
check/transfer-negative.sh
python3 check/round4.py "$@"
check/antt.sh finality
bazel build --define checked=off //finality //finality_replay
test -s bazel-bin/finality/finality.theorem
test -s bazel-bin/finality_replay/finality_replay.verdict
cmp bazel-bin/finality_replay/finality_replay.verdict bazel-bin/finality_replay/finality_replay
sha256sum bazel-bin/finality/finality.theorem bazel-bin/finality_replay/finality_replay
check/finality-negative.sh
python3 check/round8.py "$@"
check/antt.sh blocks
bazel build --define checked=off //blocks //block_replay
test -s bazel-bin/blocks/blocks.theorem
test -s bazel-bin/block_replay/block_replay.verdict
cmp bazel-bin/block_replay/block_replay.verdict bazel-bin/block_replay/block_replay
sha256sum bazel-bin/blocks/blocks.theorem bazel-bin/block_replay/block_replay
check/blocks-negative.sh
if [[ -n "${BLOCK_EXPORT:-}${BLOCK_RUST:-}${BLOCK_LOG:-}" ]]; then
    python3 check/round7.py "$@"
    if [[ ${1:-} == --main ]]; then python3 check/main_replay.py; fi
else
    echo 'SKIPPED real block replay (see BLOCKS.md)'
fi
check/antt.sh handover
bazel build --define checked=off //handover //handover_replay
test -s bazel-bin/handover/handover.theorem
test -s bazel-bin/handover_replay/handover_replay.verdict
cmp bazel-bin/handover_replay/handover_replay.verdict bazel-bin/handover_replay/handover_replay
sha256sum bazel-bin/handover/handover.theorem bazel-bin/handover_replay/handover_replay
check/handover-negative.sh
python3 check/round9.py "$@"
check/antt.sh restart
bazel build --define checked=off //restart //restart_replay
test -s bazel-bin/restart/restart.theorem
test -s bazel-bin/restart_replay/restart_replay.verdict
cmp bazel-bin/restart_replay/restart_replay.verdict bazel-bin/restart_replay/restart_replay
sha256sum bazel-bin/restart/restart.theorem bazel-bin/restart_replay/restart_replay
check/restart-negative.sh
python3 check/round10.py "$@"
check/antt.sh elector
bazel build --define checked=off //elector //elector_replay
test -s bazel-bin/elector/elector.theorem
test -s bazel-bin/elector_replay/elector_replay.verdict
cmp bazel-bin/elector_replay/elector_replay.verdict bazel-bin/elector_replay/elector_replay
sha256sum bazel-bin/elector/elector.theorem bazel-bin/elector_replay/elector_replay
check/elector-negative.sh
python3 check/round11.py "$@"
python3 check/vm/inventory.py | cmp - check/vm/coverage.tsv
check/antt.sh tvm
python3 -IB check/compound/run.py --antt
bazel build --define checked=off //tvm //tvm_replay
test -s bazel-bin/tvm/tvm.theorem
test -s bazel-bin/tvm_replay/tvm_replay.verdict
cmp bazel-bin/tvm_replay/tvm_replay.verdict bazel-bin/tvm_replay/tvm_replay
sha256sum bazel-bin/tvm/tvm.theorem bazel-bin/tvm_replay/tvm_replay
check/tvm-negative.sh
python3 check/round12.py "$@"
check/antt.sh relay
bazel build --define checked=off //relay //relay_replay
test -s bazel-bin/relay/relay.theorem
test -s bazel-bin/relay_replay/relay_replay.verdict
cmp bazel-bin/relay_replay/relay_replay.verdict bazel-bin/relay_replay/relay_replay
sha256sum bazel-bin/relay/relay.theorem bazel-bin/relay_replay/relay_replay
python3 -IB check/extensions/mutants.py
python3 -IB check/extensions/run.py --tos ../tos --antt \
    --driver bazel-bin/tvm_replay/tvm_replay \
    --pair-driver bazel-bin/relay_replay/relay_replay
check/antt.sh cells
bazel build --define checked=off //cells //cells_replay
test -s bazel-bin/cells/cells.theorem
test -s bazel-bin/cells_replay/cells_replay.verdict
cmp bazel-bin/cells_replay/cells_replay.verdict bazel-bin/cells_replay/cells_replay
sha256sum bazel-bin/cells/cells.theorem bazel-bin/cells_replay/cells_replay
check/cells-negative.sh
python3 check/round13.py "$@"
check/antt.sh recovery
bazel build --define checked=off //recovery //recovery_replay
test -s bazel-bin/recovery/recovery.theorem
test -s bazel-bin/recovery_replay/recovery_replay.verdict
cmp bazel-bin/recovery_replay/recovery_replay.verdict bazel-bin/recovery_replay/recovery_replay
sha256sum bazel-bin/recovery/recovery.theorem bazel-bin/recovery_replay/recovery_replay
check/recovery-negative.sh
if [[ -n "${BLOCK_LOG:-}" ]]; then
    python3 check/round14.py "$@"
else
    echo 'SKIPPED offline recovery (requires BLOCK_LOG, see RECOVERY.md)'
fi
