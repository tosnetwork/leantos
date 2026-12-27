# Compound stack verification

Run the independent check from the repository root with Lean on PATH and Python 3.10 or later.

```sh
python3 -IB check/compound/run.py
```

To include executable comparison, supply the Rattle program and optionally the C++ and Rust conformance programs. Each program must have its runtime libraries available.

```sh
python3 -IB check/compound/run.py --driver bazel-bin/tvm_replay/tvm_replay \
  --clients /path/to/conformance-ref-cli /path/to/conformance
```

The default check uses only files from this checkout, the Python standard library and Lean. It compiles in a temporary directory using one Lean thread. It does not invoke Git, build a VM, query a network or modify the checkout. Executable comparisons require the corresponding arguments.

## Mutable method contracts

With the checked toolchain, run `python3 -IB check/compound/run.py --antt`.
The hosted invocation checks the Lean side without needing AnTT.

[StackMethods.antt](StackMethods.antt) specifies three fields per action family.
For any incoming fault and top-relative slot indices, the fields give the
outgoing fault, the resulting depth and the source position for each
valid output. The three helpers preserve the stack on prior faults. An invalid index on a
clean stack produces fault 2 and leaves all slots in place. A successful
copy inserts at the top. Deletion removes the selected slot.

[StackMethods.lean](StackMethods.lean) proves that `Compound.Mutable`
satisfies the three helper postconditions on arbitrary lists, including the source
bounds of every output. For the driver's exchange calls, `narrowedPost`
also models conversion to u16 after the bounds checks, assuming input
depth at most 65536. It covers equal indices. Host capacity for a copy,
allocation, and translation of the pinned method bodies are assumptions.

The external `Stack.run` contract includes all branches of the hand-written
plan. Each call uses `runFault`, `runDepth` and `runSource` (0 exchange,
1 copy, 2 deletion, 3 explicit rejection, 4 rotate, 5 replace and pop,
6 reverse). For the last three tags the `direct` fields track updates
even when an earlier fault exists. A short segment or invalid replacement
sets fault 2. Valid rotations and reversals retain the old fault and
still move slots. The 0x57 overwrite precedes the call to drop_at, so
a prior fault suppresses only deletion. `planTotal` includes the default
rejection and `dispatchPost` checks the entire resulting plan.

`sequencePost` composes source indices back to the original input in
reverse order while computing fault and depth forward. Helper failures
retain earlier updates. Explicit rejection sets fault 6 even when a
prior fault exists.

Initial depth plus the total count of scheduled copies bounds every
intermediate depth, including the input to each narrowed exchange.
`dispatchPost` starts at depth at most 256 and uses the proved limit
of 15 calls per plan. It applies before metering on top-relative tags,
assuming representable inputs and successful allocation. The replay
caller restricts the argument to 65535. The dispatcher translation to
`plan` remains a manual projection of the pinned reference.

The renderer parses fifteen fields for both kernels. AnTT compares the
original definitions with the rendered terms. Lean checks the terms
against the mutable model. The gate changes a swap fault, a copy depth,
a deletion source and each dispatch and direct field separately.
It restores the original terms and checks all fourteen Lean reports.

## What passes

- The CP0 range file supplies 29 assigned intervals. Splitting at opcode boundaries gives 44 slices covering 39,927 distinct encodings. A second enumeration checks the exact available argument space, including the holes at 548000–54FFFF and 6C0000–6C0FFF.
- The proof imports the contiguous stack section of `check/vm/Machine.lean`, beginning at the Shuffle type and ending with the compound boundary audit. No alternate copy of the reference semantics is maintained here.
- `Ordinary.lean` follows forward operation lists. `Segments.lean` proves the reverse operation. `Blocks.lean` links rotation and repeated removal to the backwards position map. `All.lean` joins all 29 intervals. In particular, `Compound.agreement` proves equality of receipts at every natural depth and gas budget for an accepted encoding. The wire header decodes unambiguously and adjacent keys do not collide under the input and key bounds in `header` and `disjoint`.
- The harness checks the axiom reports for 163 declarations. It expects eighteen targeted edits of source fragments or registry metadata to fail for their stated reason, then checks that the Lean kernel rejects three excluded encodings.
- Executable Lean replay covers one request per encoding plus 972 depth and charge probes at the endpoints of each slice. Every Rattle row is checked using the complete output digest when the program is supplied. The native comparison checks versions 16 and 17, including commitment, full stack, steps and C4/C5. At target depth 256 it starts with 255 tags and executes PUSHINT 0 first. `Compound.prepared` accounts for the extra 18 gas, including the gas payload on exhaustion. The adapter also accounts for one additional step.

Every run checks that the primary requests cover each assigned encoding
exactly once in registry order. It checks the full input and output digests
and rejects a truncated or extended transcript. Two input controls replace
an encoding or change the depth while preserving the request count. When intentionally changing the cases or semantics, compare
the new transcript against the compiled Rattle driver and both native
clients before updating INPUT_SHA256 or WIRE_SHA256. Keep the expected count in sync
with the case generator and the CI documentation.

## Trust boundary and maintenance

The source audit is specific to this Rattle layout. It translates simple stack calls to the Lean operation lists and checks source fingerprints for stack branches, output, dispatch, exchange and metering. It checks the structure of preceding selectors. This uses ordinary text processing. Changes to formatting can require a review of the affected fragment. Recheck the Lean correspondence and targeted failures before revising a fingerprint.

The model uses top-relative position tags, natural arithmetic and the stated vector contracts. No theorem here verifies a compiler, a native implementation, parsing of arbitrary inputs or a full transaction. The replay samples depths and budgets. The mathematical result ranges over all depths and budgets within the stated abstract semantics.

## Mutable stack operations

The separate compound audit registers the four methods in
`tvm_replay/src/main.rt` under `STACK_REPORTS`. The 25 declarations in
`Compound.Mutable` include six shared facts and these method checks.

| Method | Principal reports | Scope |
| --- | --- | --- |
| `Stack.swap` | `swapExact` | Read both old slots before the two writes, including equal indices. |
| `Stack.copy` | `copyExact` | Read the selected slot before insertion at the top. |
| `Stack.drop_at` | `dropExact`, `dropZero`, `many` | Erase one slot, relate top deletion to pop zero, and propagate failure across repeated deletion. |
| `Stack.run` | `execute`, `runExact`, `compoundExact`, `wireExact` | Execute on fresh position tags and compare status, gas, stack and formatted numeric pairs for accepted encodings. |

The primitive model records the slots at the first fault. Subsequent
primitive calls preserve that state. The receipt exposes the prescribed
error payload. The replay checks both projections against
`Machine.compound` and emits the mutable model's rows for comparison.
It reuses the existing call table, block and segment operations and meter.
The source fragments remain pinned and the ordinary calls are checked
against their restricted translation. The correspondence of hand-written
projections to those fragments is reviewed separately.

The executable input has depth at most 256, a 32-bit budget, two zero
placeholders and a key satisfying `1000 * key + 271 < 2^64`. Arithmetic
in the proofs uses natural numbers. Numeric wire equality does not prove
the host parser, machine casts or textual printing. The agreement theorem
requires an assigned encoding and does not describe arbitrary initial
stack faults or the other driver commands.

## Dynamic stack and tuple commands

The same audit registers another 68 reports in `COMMAND_REPORTS`.
It loads both sections for each of `Machine.Dynamic` and `Machine.Tuples`
from the repository model, stopping before the later dynamic lemmas
that depend on other compound definitions.

- [DynamicCommand](DynamicCommand.lean) proves the vector operations,
  missing and invalid operand order, room checks, metering and output
  bounds. It uses the mutable swap and the existing compound wire format.
  The supported dynamic opcodes are 96 through 107 except 102.
- [TupleCommand](TupleCommand.lean) checks padding, update, indexed
  reads, nested paths, conditional insertion, faults and the two stages
  of charging after the base cost. Its output is bottom first with tuple
  delimiters. The supported bytes are 0–141, 160–167 and 176–257.
  Shape is at most 5, or at most 3 for bytes from 160 onwards.
  Conditional insertion uses depth at most 2. The argument is at most 256.

These are seven-word numeric command projections. Dynamic and tuple
rows use selectors offset by 768 and 1024, respectively. Both have depth
at most 255 and 32-bit operands and budgets. The scaled key must leave
room for 256 dynamic or 258 tuple output positions in 64 bits.
`TupleCommand.allTokens` compares two projections of the mixed stream,
including accepted compound rows. Each `retained` theorem preserves the
following projected result. A completed row may carry a VM error. An
unsupported selector or a refused stream in these models does not
specify how other commands or the host parser behave.

The runner checks the driver and helper source fingerprints and rules
out earlier selector overlap. The new models include manually translated
branches. The audit checks their internal correspondence and concrete
examples. Its 40,899-request transcript still covers compound operations
only. The separate Round 12 executable comparisons cover dynamic and
tuple operations. No compiler or native equivalence theorem is claimed.

### Dynamic input stack

[DynamicRoute](DynamicRoute.lean) connects the numeric dynamic command
to a model of the input stack built by [round12.py](../round12.py).
Selectors 864–875 except 870 encode the eleven supported operations.
The harness appends the lower argument before the upper one. It encodes
2147483646 as null and 2147483647 as the integer minus one. The argument
checks run in top-first order after the arity check.

A missing-operand flag must agree with the number of entries on the
packed stack. DEPTH ignores the flag. Zero supplies all arguments.
For a unary operation a nonzero flag must be one and the data depth
must be zero. For a binary operation flag one permits depth zero or
one. Other nonzero flags require depth zero. With a mismatched flag a
data slot may instead supply an operand. For example, selector 864
with depth two, flag one and budget 23 reports exhaustion in the numeric
command but the packed stack supplies index zero and PICK can succeed.

Under these conditions and the bounds above, the surcharge is zero.
Restoring the original slot tags gives the same wire rows and preserves
the following projected stream. The proof includes the synthesized
DEPTH value and error payloads. Native replays also require that the
packed input, including arguments, fit the adapter limit of 255 entries.
The Python projection is manual. The audit pins its context, constants
and argument conversion. It does not verify Python execution or add an
AnTT contract to the dynamic command.

### Extra noncanonical marker controls

[DynamicMarker](DynamicMarker.lean) also covers markers that disagree
with the packed arity. They are outside the canonical command samples.
Data values may replace missing operands. On success add the number
of consumed data entries to each returned position to recover its value.
The depth surcharge remains zero for data depth at most 255.

For supported rows, compare the command against the restored stack.
Their receipts and complete wire packets coincide exactly when at least
one of the following holds.

- The marker is compatible with the packed input.
- The budget is below 18.
- The packed operation has a fault and either the budget is below 68
  or the fault code is 2.

The stream result applies with the same suffix and numeric bounds as
above. [MarkerCases](MarkerCases.lean) checks 5,904 extra rows using
both Lean projections, separately from the native instruction catalog.
These are modeled comparisons. They do not add native conformance cases.

| Missing marker scenario | Equal | Both exit 14 with different costs | Different codes |
|---|---:|---:|---:|
| Both binary operands missing | 108 | 72 | 108 |
| Upper binary operand missing | 440 | 88 | 192 |
| Unary operand missing | 360 | 432 | 648 |
| Extra unary marker | 2168 | 400 | 888 |

In the middle column the numeric driver charges 68 and returns 68,
while the packed operation charges 23 and returns 23.
