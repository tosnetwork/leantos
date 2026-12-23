# Round 7 · Block execution and state publication

## Domain and evidence

This is offline execution of unsigned block contexts under the pinned
REL-02 protocol configurations. No validator network or wallets are needed.
The input commits to the block bytes (including time, logical times, order
and randomness), predecessor state and any masterchain block and state
used to obtain the configuration. Do not permute a block's transactions
or reuse a different configuration. Split and merge are out of scope.

The [native collector](check/block/native.py) checks the manifest and the
complete serialized input stream. It runs both clients in block mode.
The C++ harness and Rust block_conformance apply the supplied Merkle
update and reexecute transactions. The harnesses compare transaction and
account hashes against the applied state. The collector requires their
full effects to agree, and compares each accepted block root, post-state
root and ordered transaction and account hashes with the corpus manifest.
For negative fixtures the entire outcome and reason must match.
The [refusal replay](RECOVERY.md#refusal-order-from-projected-fields)
derives the seven observed classes from selected fields and accepted
control transactions before comparing the reasons with both engines.

The original transaction cell authenticated by each matching hash
supplies fees, exit code, abort flag and ordered message references. Read
the original message cells directly. Reserializing a decoded message may
change its representation. The collector checks the manifest's logical
time, account, exit, abort and output hashes and the previous account,
transaction and logical time when the same account changes twice.
The native effects commit to those fields through transaction hashes.
They do not independently export separate fee or message columns.

| Evidence | Count |
|---|---:|
| Accepted blocks including 144 empty blocks | 366 |
| Rejections in seven native classes | 26 |
| Transactions including six aborts and six bounced inputs | 576 |
| Ordered output messages | 112 |
| Intra-block same-account dependencies | 79 |
| Additional model-only broken-link cases | 3 |

## Model

The [Lean specification](check/block/Block.lean) and
[Rattle driver](block_replay/src/main.rt) consume authenticated receipt
projections. Each distinct 256-bit value gets a unique nonzero label.
Initial account membership and the candidate post-root come from the
native boundary. Repeated writes must match the prior account root and
transaction hash and increase logical time. The model retains the gas
and other total fees of an aborted transaction. A broken link rejects
the whole block. The final publication carries no tentative fees or
messages on rejection. With no decodable pre-root in a negative fixture,
zero denotes no publication. Reasons 1 through 7 are supplied by the
native validation boundary. Code 8 denotes a modeled dependency error.

Lean proves rollback, rejection persistence, update consistency, rejection
of broken links and exact fee summation and output concatenation for
arbitrary finite accepted lists. AnTT checks the Rattle link, charge and
publish functions. The runner limits fields to u64, with a u128 fee
accumulator below 2^120 before each charge. The tests compare receipt
order, inbound references and ordered outbound queue additions, as well
as the atomic publication. The root is an opaque authenticated value.
Neither model executes TVM, derives the Merkle update, proves correctness
of the queue import policy or derives every native reason from raw bytes.
[Round 14](RECOVERY.md#state-update-bytes-and-roots) separately checks
the serialized update, its child observations and the published root.
It also [checks prior logical times and message causality](RECOVERY.md#account-continuity-and-message-order)
across the authenticated transaction cells and verifies [block value and validator fees](RECOVERY.md#block-value-and-validator-fees).
The [six aborted transactions](RECOVERY.md#failed-transfers-and-terminal-refunds)
link back to their original senders through terminal refunds.
[Account paths](RECOVERY.md#account-paths-and-balances) link all 576 postings
to their opening and closing dictionary entries. [Settlement](RECOVERY.md#settlement-of-closed-blocks)
reconciles those paths with the aggregate balances and internal message
values in each block. [Unaffected account lookups](RECOVERY.md#unaffected-account-lookups)
are checked against the paired compressed dictionary paths. A separate
[state table](RECOVERY.md#state-roots-from-child-observations) connects
ordinary records and pruned observations to the published root.
[Tree reconstruction](RECOVERY.md#rebuilding-the-post-state-tree)
checks replacements from the previous state and all 319 consecutive
state links. The [recovery trace](RECOVERY.md#restarting-the-reconstructed-tree)
reconstructs this tree when the durable block and claim cursors reopen.
Equivalence of the full production transition remains M3.

## Reproduce

Use the [toolchain](README.md#reproduce) and clean FEE_TOS and FEE_RTOS
checkouts and TRANSFER_CLI from [the pool replay](POOL.md#reproduce).
Keep the REL-02 corpus in that checkout. Build the matching exporter
in the same CMake configuration as conformance-ref-cli. Build the Rust
example with the pinned workspace lockfile on the evidence host.

```bash
ninja -C "$TOS_BUILD" conformance-block-export
(cd "$FEE_RTOS" && cargo build --release --locked -p rtos_executor --example block_conformance)
export BLOCK_EXPORT="$TOS_BUILD/test/conformance/conformance-block-export"
export BLOCK_RUST="$CARGO_TARGET_DIR/release/examples/block_conformance"
export BLOCK_LOG="$(mktemp -d)/block"
check/antt.sh blocks
bazel build --define checked=off //blocks //block_replay
check/blocks-negative.sh
python3 check/round7.py --main
```

The transfer binary, exporter and Rust executable must match the
[reviewed digests](check/round7.py). BLOCK_LOG must be a new directory.
Keep the effects, labels and ordered inputs there. The full CI requires
both native tools. Without them the general local suite reports a skip.
The check follows the [native revision review](CI.md#reviewed-native-revisions).
