# Round 11 · Election and unfreezing

The two TVMs run the same v17 FunC elector functions. The [compiler
driver](check/elector/compile.py) extracts try_elect, compute_total_stake,
the credit and state helpers, check_unfreeze and both bonus paths from
crypto/smartcont/elector-code.fc. It injects a configuration cell for
parameter 16 and supplies the clock as an argument. The probe installs
its program as c3 for dictionary calls on both line-protocol engines.

## Scope and observations

Two already registered accounts have IDs 1 and 2, synthetic key-shaped
data and positive timestamps up to 2^31. The registration and identity
checks are assumptions. Order by decreasing uncapped stake, earlier
registration and finally decreasing ID. Cap the stake at 100 and the
16.16 factor at 2.0. Require minimum stake 5, allow one or two seats and
compare the eligible prefixes with the total minimum. The smaller prefix
wins a tie. The returned tuple contains count, first ID, total frozen,
two immediate credits, two final credits and residue. A refused election
returns a zero marker and initiates no settlement.

The [probe](check/elector/probe.fc) calls the unfreeze check twice with
maturity 20 and a configurable active epoch. A repeat cannot credit the
same frozen record twice. The 110 comparisons include both sides of
maturity, the active epoch, equal stakes and times, factor limits, caps,
small amounts, threshold rejection and reward rounding. The last pair
reinvests both credited amounts by passing the prior balances as the
next election's inputs. Each test has its own VM state. The clients
also agree on exit, commit, steps, gas and state and action hashes. One
additional injected throw after settlement must yield 86 and neither
committed hash. This exercises VM rollback, without sending transactions.

[Lean](check/elector/Elector.lean) proves conservation along arbitrary
finite account traces including failed operations, claim and reward
credit. It requires authenticated epoch amounts and a funded reward
budget. The paid-ID set models consumed records. For any list of stakes
with positive sum the unpaid rounding residue is less than the list
length. These bounds assume no ban or confiscation. A two-cycle trace
witnesses reachability. Lean also selects the earliest maximizer for an arbitrary list of eligible prefix totals. The executable compares two candidate
prefix totals. General roster selection, registration, penalties,
full wallet delivery and a proof of the production contract are outside
these theorems.

Rattle proves ranking, prefix choice, share arithmetic and release guards
against AnTT. The driver composes these decisions over u32 inputs and
u64 intermediates. The [decision maps](BRIDGE.md#function-inventory) cover
the four projected results. The contract harness and its input conversion
remain outside those proofs. Three mutations reverse equal-time ordering, select
the longer prefix on equality or delay release at maturity.

## Reproduction

Use the [controlled environment](CI.md), including TRANSFER_CLI and
FEE_TOS. Build func and fift under crypto/ in the same Ninja build as
test/conformance/conformance-ref-cli. Build the RTOS line driver with
`cargo build --locked --release -p rtos_vm --example conformance`.
Export ELECTOR_VM as the absolute path of the resulting binary.

```sh
check/antt.sh elector
bazel build --define checked=off //elector //elector_replay
check/elector-negative.sh
python3 check/round11.py --main
```

Both engine digests and the compiled probe BOC are pinned. The reviewed
settlement-only revision changes neither elector nor VM. Both revisions
therefore use the same native artifacts. Missing tools prevent full
acceptance.
