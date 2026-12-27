# Extension calls with a shared cache

This audit composes two complete public examples of F93100–03 or
F93200–02 with BLKSWAP between the calls and an implicit return.
The single-call interface remains unchanged.

## Run

Use Python 3.10 or newer and the Lean version pinned in the workflow.
Run from the repository root. The default check uses only tracked files.

```sh
python3 -IB check/extensions/run.py
```

The hosted step adds `--tos "$RUNNER_TEMP/tos"` after the existing
fetch of the TOS commit pinned in `check/round2.py`. It loads 14
original stacks by digest, checks the opcodes, reconstructs byte-aligned
linear chains and recomputes every charge plan. Two cells are treated as
equal when their complete suffixes are equal. This assumes the VM cache
uses the same identities for this restricted input class.

For an optional local comparison with both VM programs and the 126
single-call Rattle rows, supply the matching binaries and their runtime
libraries. Each native executable is expected to accept `vm` and read
one JSON request per line.

```sh
python3 -IB check/extensions/run.py --tos ../tos \
  --driver bazel-bin/tvm_replay/tvm_replay \
  --clients /path/to/conformance-ref-cli /path/to/conformance
```

## Proof and replay boundary

The audit checks the names and axiom reports for 68 theorems. It uses
the Compound checker’s restricted projection of Machine.lean and imports
the same block rotation and fee semantics.

* Pair.lean proves the relation between static prices and progressive
  reads for plans without duplicate cells within each individual call.
* Bridge.lean executes ordered reads against 209 Boolean slots. A literal
  charge is in 1–20,000. A negative token in plans.tsv denotes a cell
  from 1 through 208 and is encoded as 65,536 plus its ID. Reads cost 100
  on first access and 25 thereafter. Earlier reads within a call and
  prior cache history are allowed. The meter freezes at the first unpaid
  event while the planned result labels and hit count cover the full
  sequence. Stack operations consume exact prefixes, rotate the two
  segments according to the packed immediate and preserve the suffix.
* Acceptance.lean combines the stack, budget and cache properties.
  For an empty initial cache and correct input prefixes, the successful
  price is the sum at cold rates plus 99 minus 75 per hit. The two
  exchanged segments must each have width 1 through 16. At budgets up
  to 100,000, attempted fees are at most 120,000.

The public population has 196 ordered pairs. A separate Python oracle
checks all 19,292 requests at zero, each cumulative fee and one unit
below each fee. The input and Lean output streams are pinned. The
optional native replay compares both versions 16 and 17 for 38,584
responses per client, checking the exit, attempted gas, steps, stack,
commit flag and both state roots. Native failure stacks contain only
the attempted gas. Public result values are external inputs. The
underlying library functions and arbitrary new operands are outside
this audit.

A separate 25-budget probe reads cell 206 twice in the second call
after a first call visiting 207 and 208. It has no native fixture.
Controls reject four inventory edits, 19 false Lean assertions at the
expected lines and two request substitutions.

## Rattle and the shared terms

The hosted step also verifies seven Lean projections of nine arithmetic
expressions parsed from `relay/specs/Lib.antt` with the repository's
decision parser. The source pins cover the contracts, driver and terms.
In the controlled suite the same renderer supplies an AnTT module
checking the shared expressions by definitional equality. The compiled
driver calls the existing TVM functions for profile widths, return
fees and cold charges. It walks an actual stack vector and cache.
Each batch supplies the fee plans and up to 256 requests. A profile
has 1–91 events. The projected rows contain the ordinal, status,
attempted gas, steps, packed argument, total hits and all planned
top-relative output tags.

The controlled run requires the sibling toolchain pinned by
`check/toolchain.sh` and the original public fixtures. From a clean
checkout run the following commands, or use `check/verify.sh`.

```sh
bash check/toolchain.sh
bash check/antt.sh relay
bazel build --jobs=1 --define checked=off //tvm_replay //relay //relay_replay
cmp bazel-bin/relay_replay/relay_replay.verdict bazel-bin/relay_replay/relay_replay
python3 -IB check/extensions/mutants.py
python3 -IB check/extensions/run.py --tos ../tos --antt \
  --driver bazel-bin/tvm_replay/tvm_replay \
  --pair-driver bazel-bin/relay_replay/relay_replay
```

Nine Rattle changes must fail at their designated contracts. The pair
driver must agree byte for byte with the Lean output on the public and
synthetic populations. Two additional probes independently change a cell
identity and event order while preserving each standalone cold price.
The program compares the expected first unpaid fees. The imperative
driver and native VM loops have differential coverage. Their general
equivalence to the model remains open.

## Numeric relay driver

RelayWire.exact characterizes the successful inputs and output rows of
the numeric relay model. Fourteen plans in index order must meet length,
token, width and cold budget constraints. One to 256 queries follow.
Each has a u32 key, two plan indices and gas at most 100000. Trailing
words cause failure after the completed rows. The model keeps labels
opaque and uses the pair cost and stack projection. It assumes numeric
input and adequate host resources. It leaves text parsing, payload
computation and compiler correspondence outside the theorem.
