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
