# Round 14 · Ordered block replay after interruption

The input is an immutable sequence of 366 REL02 block contexts. Split it
at changes of state root using the pinned [round 7](BLOCKS.md) projection.
There are 47 segments. The first entry of each segment installs its own
previous state. Adjacent entries in a segment must link. Re-execution
uses the supplied previous state BOC, not a state database reconstructed
from just the previous receipt.

## What is proved

The Lean model in check/recovery/Recovery.lean gives a logical cursor
over the ordered effects. Only the next position can be committed, only
when linked and durable. A committed position is stale forever, even
after any finite sequence of interruptions and retries. Splitting at a
checkpoint preserves the result. Once complete, observing the committed
prefix is exactly folding the entire chain, for any deterministic observer.
This assumes unique transaction placement in the fixed input, atomic
publication of a prefix, and a common association of effects with positions.
It gives neither storage atomicity nor progress under perpetual crashes.

Rattle proves its cursor transition against the AnTT definition, including
monotonicity and the size bound for 32-bit indices. The Lean and AnTT
definitions are related by inspection and executable comparisons. They
have no mechanized translation theorem here. Three mutations admit stale
positions, forget durability or ignore linkage.

## What runs

Run check/verify.sh --main in the [controlled environment](CI.md).
BLOCK_LOG must name a fresh output directory for round 7. After that
step, python3 check/round14.py --main reuses the pinned contexts,
transaction projection and uninterrupted C++ receipts. It repeats real
block execution with both frozen clients and the reviewed Rust main.
Fresh processes execute batches of the remaining queue. Every committed
native result must match the uninterrupted one including state root and
ordered transaction and account hashes. Fees, input and ordered output
IDs are the round 7 projection keyed by those authenticated results.
They are not new fields returned by the native executors.

The harness persists the pending queue, cursor, root and ordered receipts
in a separate SQLite WAL database for each engine. It kills the writer
with an immediate process exit after dequeue, after receipt insertion,
before commit, after commit and after a truncating WAL checkpoint. Cuts
use fee-bearing blocks with outputs in segment 39. Each reopen checks
the exact durable prefix and remaining queue. Duplicate deliveries and
gaps leave both unchanged. Checkpoint observations determine the trace
replayed by Lean and RATOS, with intermediate positions inferred from
the verified prefix. Three additional database edits must be detected
and rolled back. The model also runs 2,324 transition cases covering
all distinct segment lengths and the empty input.

This is process failure in an offline journal around native executors.
SQLite, filesystem behavior and the pinned corpus are trusted. This
does not cover power failure, production node storage, network queues,
fork choice or reorganization.
