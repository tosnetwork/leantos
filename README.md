# LEANTOS

PR [![Pull request CI](https://github.com/tosnetwork/leantos/actions/workflows/ci.yml/badge.svg?event=pull_request)](https://github.com/tosnetwork/leantos/actions/workflows/ci.yml?query=event%3Apull_request)
· main [![Native quorum on main](https://github.com/tosnetwork/leantos/actions/workflows/ci.yml/badge.svg?branch=main&event=push)](https://github.com/tosnetwork/leantos/actions/workflows/ci.yml?query=branch%3Amain+event%3Apush)
[![License: GPL-3.0](https://img.shields.io/badge/license-GPL--3.0-blue)](LICENSE)

An independent Rattle reference implementation of selected TOS protocol rules.
It covers quorum weight, selected Simplex validator decisions, fee arithmetic,
ordinary transfers, shielded pool accounting and weighted certificate checks.
LEANTOS does not join a network,
hold validator keys, or link into the [TOS](https://github.com/tosnetwork/tos)
or [RTOS](https://github.com/tosnetwork/rtos) clients.

The [function inventory](BRIDGE.md#function-inventory) links the 359
public decisions to their Rattle contracts, Lean facts and AnTT expressions.
All 84 driver functions and methods have separate entries with conditional
Lean evidence and a check command. Entries for shared routes and helpers
describe only the behavior covered by the linked theorems. Three Stack helpers, all
Stack.run branches and the cells_replay word and emit helpers also link
external AnTT contracts for their observable effects.

## Quorum threshold

For every unsigned 64-bit total weight `t`, return the **least** integer `q`
such that `3q ≥ 2t`. For example, a total of 6 requires 4, and 7 requires 5.
The numerical result for 0 is 0. Admitting a committee, authenticating votes
and counting each signer once are outside this function's contract.

| Layer | What to inspect |
| --- | --- |
| Reference | [Simplex.threshold](https://github.com/tosnetwork/tos/blob/9eb45461ccb653cf0ed8997ee13f62ec049ab392/formal/lean/Simplex/Quorum.lean) defines `(2t + 2) div 3` on natural numbers. |
| Implementation | [Rattle library](quorum/src/lib.rt) computes `t - t / 3` using unsigned division. There is no precondition on the total. |
| Arithmetic | [AnTT](quorum/specs/Lib.antt) checks exactness and uniqueness. [Lean](check/Contract.lean) checks the contract against the imported definition, including the case `q = 0`. |
| Function | The [proof module](quorum/proofs/Lib.antt) supplies the tactic for compiler-generated obligations, including machine arithmetic and the four return clauses. |
| Replay | [Comparison harness](check/compare.py) regenerates the original 88 rows in Lean and adds six upper-bound cases. Each program runs separately. |

Write `t = 3k + r`, where `r` is 0, 1 or 2. The implementation returns
`2k + r`, so `3q = 2t + r`. The lower bound gives sufficiency and the strict
upper bound `3q < 2t + 3` gives minimality without subtracting from zero.
Only the specification multiplies large numbers. The implementation divides
by a nonzero constant and subtracts a value no larger than the original.

[Shared threshold proof](BRIDGE.md) links both specification kernels and
three native source checks through one natural-number expression.

## Validator decisions

The [second round](VALIDATOR.md) covers same-slot vote conflicts, parent
readiness and signing after durable storage. The [pure functions](validator/src/lib.rt)
have [AnTT contracts](validator/specs/Lib.antt). The [Lean checks](check/validator/Rules.lean)
connect their mathematical counterparts to Simplex. The harness runs C++
and Rust source excerpts for the shared observations. Crash and delayed-write
transitions are tested separately against the Lean model.

## Fees

The [third round](FEES.md) checks forwarding charges and the sender's share,
flat and variable gas charges, and rent for a single price period. The
[fee library](fees/src/lib.rt) uses wide arithmetic and reports when the
result exceeds u64. Lean and Rattle replay the 982 shared rows and 67
additional boundary cases. To include both native fee-table tests, set
[`FEE_BUILD` and the source paths](FEES.md#reproduce) before running the suite.

## Ordinary transfers

The [fourth round](TRANSFERS.md) follows the money from the sender through
delivery and a possible bounce. The [Rattle library](transfer/src/lib.rt)
checks transaction accounting and refusal behavior. The harness compares
43 paths with Lean and, when [native binaries](TRANSFERS.md#reproduce)
are configured, both clients. Ten more paths exercise arithmetic boundaries
in Lean and Rattle.

The [settlement printer check](check/printer/Expressions.lean) proves
a conditional evaluation derivation for the C++ and Rust expressions
of all ten settlement rules and the four additional attempt rules. [CI](CI.md#settlement-expressions) also
compares both regenerated files with the pinned source.
The [division proof](CI.md#division-and-settlement) connects the
quotient and reader checks to the trial and its transfer outcome,
conditional on the stated harness interface and message limits.

## Shielded pool

The [fifth round](POOL.md) covers deposits, transfers inside the pool,
withdrawals and the two possible payout paths. Lean proves single use of
opaque spend identifiers across arbitrary histories. Rattle checks the
accounting step and freshness predicate. The default comparison uses
frozen observations. [Fresh execution](POOL.md#reproduce) needs both clients
and the archived v16 and v17 inputs. It adds 24 duplicate-ID cases and 28
[external admission checks](POOL.md#admission-replay). [Payment traces](POOL.md#overlapping-payments)
cover two simultaneous payouts and restarts of isolated executors.

## Block execution

[Round 7](BLOCKS.md) compares both clients on 366 accepted blocks and 26
refusals, then checks ordered receipt accounting and atomic publication.
A separate [intake model](BLOCKS.md#old-messages-in-two-consecutive-admission-phases)
checks 25 possible count pairs under explicit queue and timing assumptions.

## Fixed-session finality

[Round 8](FINALITY.md) proves prefix agreement from authenticated weighted
certificates and compares 13 signing traces. See [round 7](BLOCKS.md) for block execution.
[Round 9](HANDOVER.md) covers committee transitions and conditional progress.
[Round 10](RESTART.md) checks durable signing decisions across process restarts.
[Round 11](ELECTOR.md) compares stake selection and refunds on both TVMs.
[Round 12](TVM.md) audits codepage zero dispatch, signed arithmetic, comparisons, NaN handling, bit operations, widths, shifts, selected stack operations and slice comparisons, capacity checks, cuts, splits, prefix removal, reference reads, leading bit runs, slice loads and integer loads. It also checks projected cell, builder, literal and control flow operations.
[Round 13](CELLS.md) proves variable-width BOC round trips with index and CRC options and compares native codecs.
[Round 14](RECOVERY.md) checks ordered replay, output acknowledgments and process restarts in offline SQLite and native RocksDB stores. Separate fixtures exercise C++ Manager and RootDb recovery and Rust executable restarts at genesis and after importing four masterchain and workchain blocks each.


## Weighted certificates

The [sixth round](CERTIFICATES.md) checks signer indices, duplicates,
weight limits and quorum admission. Lean connects the executable tally
to Simplex and proves agreement for final votes in one session and slot
under explicit fault and signing assumptions. The replay includes 6,536
four-way cases and 367 model-only fault and availability cases.

## Reproduce

GitHub Actions checks the 148 Lean modules, failure controls and the
pinned Lean, C++ and Rust quorum comparison. [Full verification](CI.md)
requires the separate `leantos/full` commit status from the trusted coordinator.
Run the full checks below to include Rattle and the AnTT proofs.

Use x86-64 Linux with AVX2. Build in a trusted, isolated environment with
private caches. Put four repositories side by side. From their parent directory:

```bash
git clone https://github.com/tosnetwork/leantos.git
git clone https://github.com/tosnetwork/rattle.git
git -C rattle checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
git clone https://github.com/tosnetwork/tos.git
git -C tos fetch origin refs/pull/666/head
git clone https://github.com/tosnetwork/rtos.git
```

If you already have the checkouts, keep your local changes. The harness
reads committed TOS and RTOS files by object ID without switching branches.
For the toolchain use a clean checkout at the exact revision above.

Install Lean 4.37.1, Python 3.10+, GCC with C++20 coroutines, Rust with rustup,
uv with Python 3.14 for the transfer fixtures, and
Bazel 9.3.1 (or Bazelisk as `bazel`). Follow the pinned
[Rattle build requirements](https://github.com/tosnetwork/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source).
The bootstrap can take hours. Run it once in a fresh toolchain checkout.

```bash
(cd rattle/antt && rustup target add x86_64-unknown-linux-musl)
(cd rattle/rattle && ./bootstrap.sh)
(cd rattle/rattle && echo hello | bazel run --define checked=off //tests/programs/cat)
cd leantos
./check/verify.sh
```

To replay the fixed baseline and then compare the current remote main branches:

```bash
git -C ../tos fetch origin main
git -C ../rtos fetch origin main
./check/verify.sh --main
```

For diagnostics, `./check/antt.sh` checks the natural-number lemmas only.
`python3 check/compare.py --native-only` needs no Rattle and deliberately
skips LEANTOS. Neither command alone verifies the Rattle implementation.

## Quorum comparison

The pinned TOS tree is `9eb45461ccb653cf0ed8997ee13f62ec049ab392` and the
RTOS tree is `aff10f52f35306bf772e2b2f951c2d7116a9a74d`. The harness uses
the actual C++ header twice (128-bit and forced portable) with the TOS ESBMC
weight type shim. It compiles the actual Rust quorum module with local error
types for unrelated admission helpers. The [driver](driver/src/main.rt)
accepts decimal u64 arguments and emits one input and result per line.
Parsing and printing are checked by replay, outside the pure function theorem.
See the [independent backend recheck](BACKEND.md) for the separate x86-64 artifact and its exact claim.

For the threshold, each kernel checks equality to the same restricted
arithmetic term. The connection assumes common arithmetic semantics.
There is no verified general translation between the two kernels. Sample agreement
cannot establish a theorem about the production clients. For the compiler
and hardware assumptions read the pinned [Rattle threat model](https://github.com/tosnetwork/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).

## Reading the results

During a successful `check/verify.sh` run 401 temporary mutants must fail their
functional postconditions. [The mutation test](check/negative.sh) changes a temporary copy to
return `t / 3`. It requires a failed functional postcondition, then restores
the code and builds again. [Validator mutations](check/validator-negative.sh)
exercise conflicts, missing skip certificates and early release.
[Fee mutations](check/fee-negative.sh) exercise rounding, the first share,
fixed prices, gas limits, unpaid rent and overflow. [Transfer mutations](check/transfer-negative.sh)
check accounting and rejection paths. [Pool mutations](check/pool-negative.sh)
check spend identifiers, reservations, payout phases and fee accounting.
[TVM mutations](check/tvm-negative.sh) include five initial control flow checks,
seven for references, branches and residual code, and nine for argument
counts, stack copies and caller restoration. Seven more check exception
charges, argument handling, conditional throws and exit selection.
Seven loop mutations cover count decoding and errors, price, entry,
alternate return, caller resumption and gas exhaustion.
Six register mutations check selector validity, saved bits, error priority,
observable markers, continuation selection and literal price.
Eight exit flow mutations cover saved slots, hooks, return paths,
dictionary dispatch, instruction price and operand errors.
Seven variable integer edits change length, capacity and range checks.
Eight code page and debug edits change immediate and stack selection,
string length and availability, type errors, return cost and budget equality.
Eight TRY edits change argument decoding, operand counts, entry checks,
saved prefixes, handler selection and return underflow.
Eight closure edits change literal prices, count ranges, operand priority,
binding limits, delayed failure and the three stack charge rules.
Eight storage edits test type and bound checks, shared branches,
cell counts, bit lengths, reference counts and the visit limit.
Eight gas edits change prelude charges, operand checks, limits, commit
state and the costs of suffixes, returns and exceptions.
Eight parameter edits change slot selection, short and long prices,
tuple checks, incoming values, handler cost, the gas limit comparison
and the dictionary key width.
Eight global register edits change failure priority, tuple cost and
length, missing and replaced slots, suffix charges and gas exhaustion.
One cell mutation replaces the 34-byte metadata stride with 32 bytes.
Four more change descriptor parity, partial lengths and the refusal value.
Eight address edits change length, allowed tags, exact slice consumption,
operand checks, builder capacity, errors, flags and workchain decoding.
Fourteen [recovery edits](check/recovery-negative.sh) cover the cursor, output identity, ordered persistence, interrupted repairs and source acknowledgment after a durable delivery.
Two ordering edits swap discovery ranks or misplace a singleton leaf.
Three branch edits drop the label, change the child encoding or drop the tail.
Three chain edits change the suffix threshold, root budget and cut position.
Eight dictionary wrapper edits change operand errors, capacity,
failure codes, output layouts, flags, bit and reference counts and gas.
Eight division edits change error priority, encoding width, multiplication,
power selection, result shape, subtraction, rounding and quiet overflow.
Eight configuration edits change range checks, cold load cost, instruction
width, result shape, flat gas, storage, forwarding and original fee arithmetic.
Eight dictionary read edits change operand mode, signed ranking,
key eligibility, ordering, selection, removal, reload cost and dispatch.
Eight dictionary write edits change membership, update permission,
the root mask, allocation count, old value, status, setup and fault code.
Eight prefix dictionary edits change lookup, update eligibility,
allocations, dispatch cost, fault, routing, prefix removal and bit consumption.
Eight action edits change mode validation, append behavior, serialization,
fees and costs. Eight child VM edits change setup, metering, status,
initial values and optional outputs.
Eight digest edits change fees, operand errors, setup and output
selection. Eight public operation edits change quiet handling, costs,
operand checks and fixture result selection.
Eight BLS and eight extension edits change tariff calculations, fault
selection, budget admission or public output tags and widths.
Four checkpoint edits change saved roots, publication, resumption or final status.
Four nested TRY edits change encoding fees, dispatch, resumption or exception charges.
Four credit mutations affect the limit, funding, credit and saved state.
Four nested loop edits affect routing, increments, visits and exit status.
The total includes the standalone quorum test plus 391 cases in the
shell scripts and nine [extension pair edits](check/extensions/mutants.py).
The comparison harness also rejects changed,
missing, duplicate and extra rows before replaying real inputs.

See the [pilot report](PILOT.md) for measured build times, the statement
review and the limits of the evidence. This is an experimental reference
implementation. Keep the toolchain and all build caches out of production.
