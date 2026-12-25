# Round 4 · Ordinary native-coin transfers

[Implementation](transfer/src/lib.rt) · [AnTT](transfer/specs/Lib.antt) ·
[Proof tactic](transfer/proofs/Lib.antt) · [Lean checks](check/transfer/Accounting.lean) ·
[Driver](transfer_replay/src/main.rt) · [Comparison](check/transfer/paths_test.py)

[Plain send trials](check/trials/README.md) records every attempted layout,
including failed packing attempts before the first published result.
The audit uses the settlement modules directly. The Round 4 replay above
covers the transaction path.

## What is conserved

A message with value 100 and a remaining forwarding fee of 3 holds 103
in transit. On delivery, only 100 becomes spendable credit. The other 3
goes straight to the fee pool. A transaction that charges 4 more increases
that pool by 7. Counting 103 as credit would create 3 units of money.

For every accepted call to `process`, the checked equation is

```text
old balance + incoming value
  = new balance + import + paid rent + gas + action charge
    + outgoing value + outgoing forwarding remainder
```

The action charge is the first share of a successful send or bounce, the
fine for an unsuccessful action, or zero. Unpaid rent is a liability and
does not count as money collected. The transaction total is the sum of
the four fees. The `book` function adds that sum and the arriving forwarding
remainder to the prior fee pool. AnTT's `ledger` lemma combines these two
equations, leaving all other accounts and messages unchanged.

## Contract review

The [Lean rules](https://github.com/tosnetwork/tos/blob/f076bc6d556836f1dab542f93fa8ddccad82867c/formal/lean/Transfer/Rules.lean)
use natural numbers. The Rattle functions operate on unsigned machine
integers and their contracts express the following facts in AnTT.

| Function | Checked behavior |
|---|---|
| fund | Preserve the imported value on bounceable delivery by charging rent before credit. Otherwise credit first. Split rent into paid and owed. |
| fine | Multiply the per-cell penalty by the affordable number of cells, capped at the requested count. Zero price costs zero. |
| send | The debit includes forwarding fees when the sender pays them separately. Require both enough balance and enough value to cover the fee. Split the fee and conserve funds. Failure sends nothing. |
| back | Return only incoming value left after gas and forwarding fees. Exactly enough produces a zero-value bounce. |
| process | Classify admission and action, check each component, preserve the balance on refusal and conserve the accepted transaction. |
| book | Separate transaction fees from the forwarding remainder collected on arrival. |

Input mode 0 is external, 1 bounceable internal and 2 other internal.
Compute kinds 0–4 are refused, skipped, failed, done and send. Status 0
refuses without a committed outcome. Status 1 sends, 2 ignores an unfunded
action, 3 reports that action failure, 4 bounces, 5 cannot afford a bounce
and 6 accepts without a send. A refusal leaves the account and transit
state alone. Zeroes in the refused output denote absent charges and debt
updates. They do not erase a liability.

The input balance, incoming credit, requested value and forwarding charge
are below 2^120. The first share cannot exceed that charge. External credit,
internal import costs and skipped gas must be zero. Prices and gas units
are u64, sizes and elapsed seconds u32. The driver reuses the [fee
functions](FEES.md), including their rent price bounds. Arithmetic uses
u128 for intermediate balances. Each input to `book` must be below 2^124.
These are arithmetic preconditions. Encoding a resulting balance into a
coin field is outside the model.

[Accounting.lean](check/transfer/Accounting.lean) checks rent order,
successful send and bounce conditions, and derives the posting equation
from the imported `run_conserves` theorem. It uses the imported path
conservation theorem for duplicate-free accounts and sane price splits,
and reports the axioms of the settled-path theorem. AnTT and Lean check
their own statements. The [decision maps](BRIDGE.md#function-inventory)
check funding, fines, sending, bounce, final status and bookkeeping under
their documented assumptions. Driver composition and production client
equivalence remain open.

## Replay and limits

The [harness](check/round4.py) pins TOS `f076bc6d` and RTOS `44ef2486`.
It checks both case files and both frozen results by digest, rebuilds the
Lean calculator and runs the pinned TOS comparison. The C++ emulator and
Rust executor each consume their own account states and outgoing messages.
The native comparison checks transaction and account hashes as well as
observed phases. LEANTOS receives only decimal inputs derived from the
same commands as Lean. It recomputes fees, selects prices by chain and
uses its own resulting balances and messages for the next step.

One process runs each path, with one or two distinct accounts and at most
one message in transit at a time. A self transfer reuses the same account
index. Each step checks the initial total against balances plus in-flight
funds plus cumulative fees. The harness compares the account, outcome,
balance, debt, fees, action, bounce, full abstract outgoing message and
total with Lean. The [input adapter](check/transfer/paths_test.py) shares
the pinned fixture decoder with the Lean harness. VM outcomes, message
sizes and rent observations come from the fixtures. LEANTOS does not
execute contracts, verify wallet signatures or reproduce serialized hashes.

| Corpus | Paths | Accepted | Refused |
|---|---:|---:|---:|
| Lean, LEANTOS and both native clients | 43 | 73 | 6 |
| Additional Lean and LEANTOS boundaries | 10 | 18 | 1 |

The common paths include same-address and cross-chain delivery, insufficient
funds with both error policies, debt, skipped or failed execution and bounce
delivery. The extra paths cover exact and short payments, zero-priced
fines, a 120-bit starting balance, rent order and unaffordable gas.
The model excludes extra currencies, multiple actions, special accounts,
account deletion or freezing, size-limit violations and concurrent delivery.

[Seven mutations](check/transfer-negative.sh) must fail named postconditions.
They alter rent order, exact debit, the forwarding remainder, exact bounce,
gas admission, the penalty divisor and collection on arrival. Comparison
controls perturb balances, fees, messages, step counts and case IDs.

## Reproduce

Start with the [toolchain setup](README.md#reproduce). The transfer harness
uses Lake and the pinned client's frozen uv environment. For the native
pass, supply trusted builds from the exact revisions below. Paths are
examples. The harness logs binary digests. Check provenance separately.

```bash
# TOS f076bc6d556836f1dab542f93fa8ddccad82867c with submodules initialized
# RTOS 44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc
export FEE_TOS=/path/to/clean/tos FEE_RTOS=/path/to/clean/rtos
export FEE_BUILD="$(mktemp -d)"
./check/fee-native.sh
ninja -j 8 -C "$FEE_BUILD/cpp" emulator conformance-ref-cli
(cd "$FEE_RTOS" && CARGO_TARGET_DIR="$FEE_BUILD/rust" cargo build --release --locked -p rtos_executor --example txn_execute)
export TRANSFER_EMULATOR="$FEE_BUILD/cpp/emulator/libemulator.so"
export TRANSFER_CLI="$FEE_BUILD/cpp/test/conformance/conformance-ref-cli"
export TRANSFER_EXECUTOR="$FEE_BUILD/rust/release/examples/txn_execute"
export TRANSFER_LOG="$(mktemp -d)"
./check/verify.sh --main
```

Use an empty log directory per run or omit TRANSFER_LOG. With none of
the three native binary paths set, the script prints a native skip and
runs the Lean and LEANTOS checks only. A partial set fails. The main pass
compares fetched tips with the transfer pins and requires renewed review
on a change. For the transfer replay alone after building the driver, run
`python3 check/round4.py`. This omits Rattle proof builds and mutations.
The binary is compared with the Bazel verdict output. Independent backend
verification remains open. GitHub's quorum job does not run this suite.

For additional reviewed revision pairs and the separate transfer-main
logs, see [the native revision review](CI.md#reviewed-native-revisions).
