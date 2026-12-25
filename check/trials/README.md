# Plain sends, one layout at a time

This audit records what a sender has computed before packing, what survives
packing and the single change to the action book. It covers ordinary
internal sends in modes 0 through 3. Layouts are supplied observations.
The design targets version 17, after admission, with no prior actions.

Run from the repository root with Lean 4.37.1, Python 3.11 or later,
a C++20 compiler with unsigned 128-bit integers and Rust 2021.

```sh
python3 -IB check/trials/run.py --tos ../tos --rtos ../rtos
```

The two arguments are local Git repositories containing the commits in
[run.py](run.py). Hosted CI fetches TOS `16edc478` and RTOS `5a10448e`.
Add `--baseline` to also replay the earlier native TOS `8498c70b` and RTOS
`bf13fae2` against the same Lean specification. The runner reads Git
objects and builds in a temporary directory. It needs no node or private
replay files.

## What is proved

[TrialTrace.lean](TrialTrace.lean) imports the existing [layout and reader
proofs](../printer/Layouts.lean). Given a valid read budget, the observation
before packing equals the projection of the unprinted settlement rules.
The end after packing and the resulting book agree with `Transfer.attempt`
and `Book.finish`. A failed pack leaves the original book unchanged,
including skipped actions. The trace stops at the first decision, including
a refusal. It has no terminal record exactly when the layout list is
exhausted without a decision. Decoding recovers each terminal result.
The first terminal observation characterizes the selected result in both
directions. The list theorems allow any finite length.

## What is compared

Each of 12,096 distinct requests supplies three layouts. The native drivers
call the original allowance, reading, packing, finish and answer functions.
A row contains the request number, zero-based position, read budget, ten
reading fields, ten terminal fields, eight book values and the reported
answer. The fields in order are arithmetic success, packing success, raw
code, debit, net amount, first fee share, remaining fee, fine, cells and
bits. A refusal keeps its fine and clears the other amounts and counts.
Root width 1024 represents packing failure in the input. An absent end uses
ten zeroes and answer 99 in the trace. Neither sentinel is a wire value.

The audit pins the inputs and Lean transcript, compares every byte of the
native results and requires all fifteen combinations of position and raw
outcome (sent, 37, 40, 47 and retry). Controls change four definitions in
Lean, the root count in each native module and five aspects of the transcript.
The Lean mutations must break a named theorem and a computed witness.
The drivers then rebuild from the original sources.

The fixtures exercise amount, price, size and layout boundaries. They
include synthetic counts and may describe layouts a real reader never
produces. Compiled comparisons are finite. The proof does not establish
native admission, traversal, serialization, fallback to the legacy handler,
the outer transaction write or compiler correctness. The independent
Rattle transfer checks remain in [Round 4](../../TRANSFERS.md).
