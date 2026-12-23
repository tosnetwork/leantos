# Round 14 · Ordered block replay after interruption

The input is an immutable sequence of 366 REL02 block contexts. Split it
at changes of state root using the pinned [round 7](BLOCKS.md) projection.
There are 47 segments. The first entry of each segment installs its own
previous state. Adjacent entries in a segment must link. Re-execution
uses the supplied previous state BOC, not a state database reconstructed
from just the previous receipt.

## What is proved

[Recovery.lean](check/recovery/Recovery.lean) advances a cursor only for
the next linked, durable block. At each step it emits the block position
or the chain length as a sentinel. The replay function looks up each
emission in the immutable chain. Induction proves that resuming at
any cursor reconstructs exactly the committed prefix. Concatenating
that prefix and the pending queue gives the original chain.

For any list of transaction IDs or ordered outputs per block, the same
partition holds after flattening. If transaction IDs are unique across
the input, no replayed ID is applied twice or remains in the pending
queue. Fees on both sides sum to the unbroken total. Folding a
deterministic state update over the emitted suffix gives the state at
the resumed cursor. These theorems require atomic publication of each
block. They assume neither eventual delivery nor progress after an
unbounded number of interruptions.

Rattle proves the cursor and emitted position against AnTT, including
the sentinel at the maximum u32 length. The [decision
maps](BRIDGE.md) connect both expressions to Lean. The recovery
controls change the stale check, durability, linkage and emission
condition. All four mutations must fail the intended proof.

## What runs

Run check/verify.sh --main in the [controlled environment](CI.md).
BLOCK_LOG must name a fresh output directory for round 7. After that
step, python3 check/round14.py --main reuses the pinned contexts,
transaction projection and uninterrupted C++ receipts. It repeats real
block execution with both frozen clients and the reviewed Rust main.
For the [integrated C++ send trees](CI.md#integrated-c-sends), it also
runs the rebuilt C++ client. The runner finishes the frozen clients
before selecting the shared libraries for the fourth run.
Fresh processes execute batches of the remaining queue. Every committed
native result must match the uninterrupted one including state root and
ordered transaction and account hashes. Fees, input and ordered output
IDs are the round 7 projection keyed by those authenticated results.
They are not new fields returned by the native executors.

The harness persists the pending queue, cursor, root and ordered receipts
and a transaction index in a separate SQLite WAL database per engine.
All 576 transaction hashes in the fixed input must be distinct. A
unique constraint also rejects reinsertion at a new block position.
The writer exits immediately after dequeue, after receipt insertion,
after the first of four transaction rows, before commit, after commit
and after a truncating WAL checkpoint. Cuts
use fee-bearing blocks with outputs in segment 39. Each reopen checks
the exact durable prefix, transaction and account hashes in order,
and the remaining queue. Duplicate deliveries and
gaps leave both unchanged. Checkpoint observations determine the trace
replayed by Lean and RATOS, with intermediate positions inferred from
the verified prefix. Five additional database edits must be detected
and rolled back, including missing transaction rows and a changed
account hash. The model also runs 2,330 transition cases covering
all distinct segment lengths, the empty input and the u32 sentinel.

This is process failure in an offline journal around native executors.
SQLite, filesystem behavior and the pinned corpus are trusted. This
does not cover power failure, production node storage, network queues,
fork choice or reorganization.

## Native storage

The second replay uses the same production storage interfaces as the
validator builds. C++ opens `td::RocksDb` at TOS `f076bc6d` and calls
`begin_write_batch` and `commit_write_batch`. Rust opens
`storage::db::rocksdb::RocksDb` at RTOS `44ef2486` and calls
`RocksDbTable::write_batch_sync`. Both perform synchronous writes with
the WAL enabled. These are frozen storage implementations even when the
block executor comes from a newer reviewed revision. The C++ `tddb`
and Rust `rtos/storage` sources are unchanged at `5c96280f` and
`ce2b5d61`, respectively.

[Build the adapters](check/recovery/build-store.sh) from the two pinned
archives with the fee environment, Clang, CMake, Ninja and an offline
Cargo cache for the storage crate. Use an absolute path to a new
directory. The command only adds a target to each private source copy.

```bash
check/recovery/build-store.sh "$NEW_BUILD"
export RECOVERY_TOOLS="$NEW_BUILD/tools"
python3 check/round14.py --main
```

This assumes the earlier model build and round 7 corpus. The controlled
runner checks [both adapter sources and executable hashes](check/recovery_store.py).
Build paths and toolchain versions can change native executable hashes.
Review every new build before replacing an approved digest.

The [C++](check/recovery/store.cpp) and [Rust](check/recovery/store.rs)
adapters take batches from a single offline writer. Each batch tests
key values before applying its puts and deletions. A block requires the
current position, previous root within its segment, pending block ID,
current fees and output count, and absence of each transaction hash.
Publishing appends outputs numbered in receipt order. A separate batch
claims only the next output with the exact ID and records the claim at
that ordinal. The guards and schema belong to the test harness.

Each executor runs once without interruption and again in fresh batches
starting from the observed database cursor. At three nonempty blocks
and three output claims the writer exits before submitting, immediately
after synchronous commit, or after WAL synchronization and memtable
flush. Reopening in another process must reproduce every key and value
of the expected prefix and both queues. The first interruption leaves
the tentative output or block uncommitted. Subsequent commits append
more outputs while older ones remain pending. Delayed block deliveries,
wrong IDs, gaps, old ordinals and empty-queue requests must fail. Both
final stores must match exactly, including 112 claims, all account
and transaction hashes, the state root and 635046055 in total fees.
Seven on-disk changes to progress, root, fees, a transaction, the
acknowledgment cursor, a claimed ID and pending membership must be
detected individually. The test restores the original data.

Lean proves that after any finite interleaving of published outputs
and acknowledgment attempts, the claimed prefix followed by the
remaining FIFO equals the full list of published outputs. A successful
claim requires a matching ordinal, matching head ID and durable commit.
The proof permits repeated message IDs. The [decision map](BRIDGE.md)
links `Recovery.acknowledge` to AnTT `ack`. Rattle checks the cursor
bounds and the implementation of this rule. The runner compares both
models against the observed prefixes and an eight-step edge trace,
including equal IDs at adjacent positions. Two additional proof edits
change the position check and ID equality.

This checks process failure at production database API boundaries in
an isolated harness. It assumes a single writer, the immutable fixture
projections, and atomic synchronous batches. Real node startup, the
validator's multi-database commit sequence, network delivery, external
side effects and power loss remain outside the claim.
