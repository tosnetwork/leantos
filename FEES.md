# Round 3 · Fee arithmetic

[Pure functions](fees/src/lib.rt) · [AnTT](fees/specs/Lib.antt) ·
[Proof tactic](fees/proofs/Lib.antt) · [Lean theorems](check/Fees.lean) ·
[Oracle](check/FeeOracle.lean) · [Rattle driver](fee_replay/src/main.rt)

## Contract review

Prices and charges use integer units. Let `D = 65536` and
`w = bit_price × bits + cell_price × cells`. The reference is
[Transfer.Rules](https://github.com/tosnetwork/tos/blob/f076bc6d556836f1dab542f93fa8ddccad82867c/formal/lean/Transfer/Rules.lean).
The caller supplies the chargeable size and the applicable price schedule.

| Rule | Result | Lean check |
|---|---|---|
| Upward rounding | Least q with x ≤ qD | ceiling, alternate |
| Forward | lump + ceil(w / D) | forward |
| First share | floor(fee × fraction / D) | first, split_fee |
| Gas | flat + ceil(price × max(used − limit, 0) / D) | gas |
| Single-period rent | ceil(w × seconds / D) + owed | rent |
| Checked u64 view | min(result, 2^64) encoded in u128 | overflow |

AnTT uses natural numbers for the specification and proves both inequalities
for each rounding direction. Rattle handles zero separately and computes
`1 + (x − 1) / D` for positive x. This works even at u128 maximum, where
adding 65535 first would overflow. The gas branch subtracts only above
the flat limit. Rent multiplies by duration before rounding. Lean proves
the first share plus the remainder equals the charge for fractions below D.

The compiler checks the seven total functions against the contracts over
these domains, including machine arithmetic and preconditions at calls.

- Prices, lump, flat charge, limit, usage and debt are u64. Counts and
  duration are u32. Each weighted sum is below 2^97. Each forward result
  is below 2^112, sufficient for multiplication by a u16 fraction.
- Rent restricts each price to less than 2^63. The weighted rate is then
  below 2^96, so the duration product fits u128. Gas uses one u64 product.
- The driver prints a row ID, the wide amount, first share (zero outside
  forwarding) and the checked view. Only the last field reserves 2^64 for
  overflow. This diagnostic is specific to LEANTOS. It does not prescribe
  client behavior or change the protocol's coin range.

[Seven decision maps](BRIDGE.md#function-inventory) check the shared
fee expressions. Price and size projections are reviewed assumptions.
The driver, input conversion, production clients and machine code have no
independent end-to-end equivalence proof here. This work excludes routing,
multi-period rent, failed-action fines, settlement and balance changes.

## Coverage

[Replay](check/round3.py) regenerates the table using Lean, pins its SHA-256
and compares every byte with both repositories. The native tests independently
compare each row to the same table. The [C++ test](https://github.com/tosnetwork/tos/blob/f076bc6d556836f1dab542f93fa8ddccad82867c/crypto/block/test-fee-table.cpp)
checks both forwarding widths. The [Rust test](https://github.com/tosnetwork/rtos/blob/44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc/block/src/tests/test_fee_table.rs)
uses the block crate. Both exercise base and masterchain rent prices.

| Cases | Lean and Rattle | C++ and Rust |
|---|---:|---:|
| Forward and first share | 702 | 702 |
| Gas | 105 | 105 |
| Rent, no prior debt | 175 | 175 |
| Extra forwarding boundaries | 24 | — |
| Extra gas boundaries | 16 | — |
| Extra rent including debt | 14 | — |
| Raw upward rounding | 13 | — |

Of 1,049 distinct inputs, 41 produce amounts exceeding u64. These belong
to the supplementary corpus. The clients may use different signed scalar
conversions or representability limits outside the fixed table. No native
agreement is claimed for the extra cases.

[Mutation checks](check/fee-negative.sh) change one operation at a time
and require a failed return clause. The original must build again.
Comparator controls corrupt each output field and introduce missing,
duplicate and extra IDs before the real run.

## Reproduce

Follow the [toolchain instructions](README.md#reproduce). From LEANTOS, the
following runs the complete suite. The native checks require clean client
checkouts at the pins below, initialized TOS submodules, Clang, CMake,
Ninja, the client build dependencies and the Rust toolchain pinned by RTOS.
Use dedicated clean copies if your sibling repositories have local work.
The sibling Git repositories must still contain the referenced commits.

```bash
export FEE_TOS=/path/to/clean/tos       # f076bc6d556836f1dab542f93fa8ddccad82867c
export FEE_RTOS=/path/to/clean/rtos     # 44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc
export FEE_BUILD="$(mktemp -d)"
git -C ../tos fetch origin main
git -C ../rtos fetch origin main
./check/verify.sh --main
```

With no FEE_BUILD the suite prints a skip for the two native fee builds.
Run [check/fee-native.sh](check/fee-native.sh) separately with the same
environment to repeat those checks. The native builds always use the
pins. The optional main pass repeats the Lean/Rattle comparison and
table checks at fetched tips. At initial acceptance the tips matched the
pins. Count the cases once. [CI](CI.md) runs Lean on hosted runners and the full native and Rattle checks on the trusted coordinator.

## Correspondence of the seven functions

After compiling the selected Transfer.Rules, `python3 check/round3.py --main`
runs [fee_map.py](check/fee_map.py) once per revision. It generates seven
equalities in each kernel from shared natural-number terms. Lean checks
the actual definitions below or their indicated arithmetic subterms.
AnTT checks the actual fee module extended in a temporary directory.
The checker matches the argument order and exact result clauses in the
Rattle library. The normal library proof still checks implementation
against contract. Both kernels must reject a forward rounding constant
of 65534 and then accept the restored 65535.

| Rattle | Lean target | AnTT right-hand side | Domain and output |
|---|---|---|---|
| ceil | shiftUp | up | u128 to rounded u128 |
| weighted | sum inside MsgPrices.forward | inline products and sum | u64 prices and u32 sizes to u128 |
| first | MsgPrices.first | inline product and quotient | fee below 2^112 and u16 fraction to retained u128 |
| narrow | min amount (2^64) from FeeCheck.overflow | cap | u128 to u128 with 2^64 as overflow sentinel |
| forward | MsgPrices.forward | forward | u64 prices and u32 sizes to u128 |
| gas | GasPrices.fee | gas | four u64 inputs to u128 |
| rent | RentPrices.due | due | prices below 2^63, u32 sizes and time, u64 debt to u128 |

These functions are pure. There is no state transition or exception
result. Violating a precondition is outside the claim. The weighted
sum has no separate Lean declaration. The full forward and rent checks
bind the expression at its use sites. The overflow check uses a
mathematical minimum, separate from native error reporting. Trust the
term generator, field assignments, the connection between the two
interpretations of natural arithmetic and the translation of strict
comparison to AnTT ltb. These checks do not establish the native callers'
preconditions or the correctness of a complete transaction.
