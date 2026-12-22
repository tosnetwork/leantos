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
  does not derive hidden amounts, validate proofs, model parallel payout
  identities or implement the VM. The post-state backing check alone cannot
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
`check/verify.sh` for proofs, seven named pool mutants and frozen replay.
Run `python3 check/pool-controls.py` for separate process failures on
altered, missing, duplicate and extra driver rows and a restored replay.
The CI quorum job does not run the pool proof.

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
native main has moved, repeat at the pins without `--main` and review the
new revisions separately before claiming current parity.
