# Round 5 · Shielded pool accounting

The reference tracks public liabilities in tomis. A pool claim, a pending
payment and a recipient's account balance represent different stages of
settlement. Counting a withdrawal as immediately delivered would hide a
failed delivery.

## Statement review

The table maps [Lean](check/pool/Pool.lean) to [AnTT](pool/specs/Lib.antt)
and [Rattle](pool/src/lib.rt) by hand. Each event is for one pool and at
most one tracked pending payment. The aggregate reservation count may
include earlier payments.

| Event | Change in liability | Other effects on success |
|---|---|---|
| 1 deposit | Add positive principal | Append one commitment |
| 2 transfer | Zero | Append three commitments and consume two IDs |
| 3 withdrawal | Subtract positive face value and positive pool fee | Same appends as transfer, reserve one recovery slot, move from idle to in flight |
| 5 delivery | Zero | In flight to idle. The pool receives no acknowledgement and keeps the reservation |
| 6 return | Zero | In flight to returning. The recipient emits a bounce |
| 4 recovery | Add the positive part of returned value less the recovery charge | Returning to idle, consume one reservation even for dust, append one commitment only for positive recovery |

* Lean uses natural numbers. Rattle uses u128 amounts with a strict
  2^120 coin bound on liability, principal and fee. The backing observation
  is the post-transaction pool balance less its floor. Successful transitions
  respect that limit and both 2^32 tree capacities, counting reservations
  against commitment space. The initial spend index includes a sentinel.
  Lean's proposals and admission test correspond to AnTT shape, route,
  delta, leaves, spend, reserve and allowed. The Rattle contract fixes the
  decision in both directions and all returned fields. Rejection retains
  protected state. It can still cost gas or generate a refund.
* Lean proves atomic rejection, backing and capacity, deposit, transfer,
  withdrawal and recovery equations. Its list model proves by induction
  that **neither** ID from any successful spend can occur in either position
  of another successful spend across arbitrary intervening steps. Rattle
  proves the distinctness and nonmembership decision given two membership
  bits. The [driver](pool_replay/src/main.rt) scans the history and commits
  labels only on success. That wiring and the empty initial label namespace
  are tested. The induction proof applies to Lean.
* Each posted account transaction satisfies
  `old + credit = new + total fees + outgoing face + remaining forwarding fee`.
  The cash function requires sufficient funds. AnTT's reconcile substitutes
  liability plus surplus for the new pool balance. A pool fee reduces
  liability and stays in the pool. The recovery charge uses the configured
  compute ceiling, which can exceed the actual gas bill.
* Eligibility is conditional on external admission, including evidence,
  denomination, anchors, fee policy, VM checks and matching the payout.
  The route assumes authenticated messages for that payment. The model
  does not derive hidden amounts, validate proofs, track multiple payout
  identities in the original driver or implement the VM. The post-state backing check alone cannot
  predict the contract's pre-execution gas margin. Cross-language equivalence,
  driver I/O, compilation and native code correctness remain unproved.

## Observations

[Native replay](check/pool/native.py) uses the pinned TOS
[contract](https://github.com/tosnetwork/tos/blob/f076bc6d556836f1dab542f93fa8ddccad82867c/crypto/smartcont/tos-shielded-pool-v1.fc)
(deposit lines 139–202, spend 215–346, bounce 376–452) and the transaction
engines at the revisions in [round2.py](check/round2.py). Each consumes its
own preceding shard account. We compare transaction, account and shard
account hashes, require archived receipts for the original 16 transactions,
decode data cells and check that the actual outgoing cell becomes the next
input. Both versions use alternative continuations from a common prefix.

Per engine there are four pool deployments, eight deposits, two transfers,
two withdrawals, four rejected repeats, two destination deployments,
two deliveries, two returns and two recoveries. All 28 post transactions.
Setup is outside the state model. The other 22 executions expand to 34
observations across eight paths when shared prefixes are repeated.
Repeat requests abort with exit 152 at the current anchor check and retain
the exact pool data hash. They do not isolate the native duplicate-ID check.
The history tests independently vary all four repeated-ID positions with
eligibility enabled. Another 39 model paths (93 steps) include invalid
edges, threshold dust, capacity, overflow and failed admission.

Each [frozen path](check/pool/vectors.json) starts after pool deployment.
Each pair contains the event (operation, amount, fee, backing, eligibility,
two opaque labels and five cash inputs in function order) and observation
(success, liability, commitment index, spend index, reservations, phase,
history size, touched account balance). Phase is trace metadata. History
size comes from the index minus the sentinel. For a bounce the receiver
transaction aborts but the return edge succeeds. Labels denote the same
two inputs on a repeated request. The projection contains no private keys.

## Reproduce

Follow the [toolchain instructions](README.md#reproduce). Run
`check/verify.sh` for proofs, eight named pool mutants and frozen replay.
Run `python3 check/pool-controls.py` for separate process failures on
altered, missing, duplicate and extra driver rows and a restored replay.
[CI](CI.md) runs Lean on hosted runners and the full pool proof and native replay on the trusted coordinator.

For fresh offline replay use Python 3.11+, uv and the pinned TOS Python
environment. Obtain the archived inputs listed in [input.sha256](check/pool/input.sha256)
and exact evidence binaries pinned by [round5.py](check/round5.py).
Set absolute paths as below. Fetch origin/main in both configured native
checkouts before running the pool check. The earlier rounds also use the
sibling checkouts described in README.md.

```bash
export FEE_TOS=/tos/fv/clean/tos FEE_RTOS=/tos/fv/clean/rtos
export POOL_SOURCE=/datax/rtos-conformance/2026-12-21-shielded-pool-replay
b=/tos/build/fv-evidence-5
export TRANSFER_EMULATOR=$b/build-tos/emulator/libemulator.so
export TRANSFER_CLI=$b/build-tos/test/conformance/conformance-ref-cli
export TRANSFER_EXECUTOR=$b/build-rtos/release/examples/txn_execute
export POOL_LOG="$(mktemp -d)/records.jsonl"
check/verify.sh --main
```

The log path must be new. A missing archive setting prints a skip for
fresh execution. The numeric projection remains runnable independently.
With fresh execution, changed binary or input hashes fail closed. If a
native main has moved outside the reviewed pairs, repeat at the pins without `--main` and review the
new revisions separately before claiming current parity.

## Admission replay

With the native settings above, set ADMISSION_LOG to a second new file.
Run `python3 check/round5.py --main` after building pool_replay. Cargo builds
[paths.rs](check/pool/paths.rs) in a temporary archive of the pinned
shielded-pool-circuit sources with the original lockfile. All transactions
use existing public test inputs on isolated engines. No live ledger is used.

[The driver](check/pool/admission.py) executes 68 transactions per engine
including setup and successful controls. The 52 new paths share prefixes.
They yield 172 four-way accounting observations, separate from the original
47 paths. Both native engines must agree on transaction, account and shard
hashes, gas-inclusive fees and the refund. Each failed transaction aborts,
leaves the entire pool data hash unchanged and balances incoming cash,
fees, bounced value, forwarding cost and final balance.

* For each version and operation we map the two full identifiers and a fresh
  value injectively to labels 1, 2 and 3. For either original identifier,
  repeat it within the pair or reuse it in either slot after a successful
  spend. Use the actual current anchor and authenticate the predecessor
  against the appropriate tree, including any tentative first insertion.
  All 24 failures must reach imt_insert exit 116. These tests stop before
  signature and proof checks. The accounting comparison deliberately sets
  the other eligibility flag true to exercise freshness independently.
  On a second withdrawal the single-payment model can also refuse on phase
  or debt. Only the native trace establishes the actual rejection site.
* The 28 input cases require digest and second signature refusal (137, 138),
  invalid proof layout (241), verifier decoding error (11) and a changed note
  (262). Withdrawals also change recipient and fee (262) and use a disallowed
  denomination (202). Changing one permitted amount to another (1 to
  10 TOS) reaches proof rejection (262) on both versions. Exit 202
  establishes policy enforcement before proof checking. In the pinned
  shielded/transact.fc, public_inputs_of passes the amount as well as fee
  and recipient hash to the verifier.
* In Lean, Pool.unauthorized rules out state writes for error, refusal,
  a failed binding or a false eligibility flag. Pool.authorized reduces a
  bound positive result to the existing accounting step. The executable
  comparison projects every negative input result to false, retaining the
  exact exit only on the native side. The Rattle contract consumes that
  boolean. Both models assume the external verifier and value binding.
  No cryptographic security or production refinement theorem is claimed.

## Overlapping payments

The [second driver](payments/src/main.rt) indexes phases by both halves of
the full intent digest. It checks the payment transition and reuses the
verified accounting and cash functions. No slot is reused after delivery
or recovery. The original single-payment driver still uses local phases.
Lean proves terminal absorption and exclusion of a second settlement
after any finite sequence of notifications. Other identifiers retain their
phases. Splitting a history and resuming gives the same book as one fold.
[The Lean oracle](check/pool/Payments.lean) uses distinct synthetic spend
labels per withdrawal. Payment uniqueness and spend uniqueness are
different properties. The model assumes authenticated messages and valid
spend evidence. Receipt lookup and the projection between the two
specifications remain trusted.

With the same native settings, set PAYMENTS_LOG to a third new file.
Build //payments as well as //pool_replay and run the round-five command.
The [native driver](check/pool/multiple.py) extracts inputs from the
pinned pool-history-development.json, defers the first return, and executes
the second withdrawal against its preserved anchor. It matches both full
digests to the original requests and payouts. Returned bodies must match
the corresponding payout. Each engine runs 84 transactions across v16 and
v17 including deployment, four deposits, a top-up, two withdrawals and
destination setup per version. The 18 paths repeat shared prefixes for 102
observations. They cover all six interleavings of two returns followed by
their respective recoveries, and all three interleavings of a return and
recovery with a delivery. Reservations fall on recovery, including dust,
and remain held on delivery under V1. Different note order can give
different roots. Compare clients at the same order.

Twelve new processes [reload](check/pool/resume.py) saved shard and
message records for a return, a second recovery and a delivery. Require
identical transaction and post-state hashes. This exercises executor
restart from serialized inputs, not a validator database or network crash.
Four further model paths exercise duplicate notices, payment IDs sharing
either 128-bit half and amounts below, at and above the recovery charge.
The pool contract stores an aggregate reservation count. At-most-once
physical delivery is an assumption on the authenticated queue. The map
belongs to the reference observer and the proof does not imply native
deduplication of arbitrary external notifications.

The four pure notification controls also run without native material.
For an explicitly reviewed main revision with unchanged pool and engine
sources, see [the native revision review](CI.md#reviewed-native-revisions).
