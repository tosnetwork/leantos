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

## What passes

- The CP0 range file supplies 29 assigned intervals. Splitting at opcode boundaries gives 44 slices covering 39,927 distinct encodings. A second enumeration checks the exact available argument space, including the holes at 548000–54FFFF and 6C0000–6C0FFF.
- The proof imports the contiguous stack section of `check/vm/Machine.lean`, beginning at the Shuffle type and ending with the compound boundary audit. No alternate copy of the reference semantics is maintained here.
- `Ordinary.lean` follows forward operation lists. `Segments.lean` proves the reverse operation. `Blocks.lean` links rotation and repeated removal to the backwards position map. `All.lean` joins all 29 intervals. In particular, `Compound.agreement` proves equality of receipts at every natural depth and gas budget for an accepted encoding. The wire header decodes unambiguously and adjacent keys do not collide under the input and key bounds in `header` and `disjoint`.
- The harness checks the axiom reports for 70 declarations. It expects nine targeted edits of source fragments or registry metadata to fail for their stated reason, then checks that the Lean kernel rejects three excluded encodings.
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
