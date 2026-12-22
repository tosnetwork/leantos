# Round 12 · Codepage zero and arithmetic

**Partial.** The [interval inventory](check/vm/coverage.tsv) covers codepage
zero as initialized without debugging. Columns give hexadecimal start,
exclusive end, minimum version (zero means no wrapper), base instruction
width, dispatch coverage and body status. All 756 intervals have a dispatch
rule, including 122 unassigned intervals. Of 634 assigned intervals, two
have a bounded executable arithmetic model and 632 still need body models.
An interval can describe many parameterized instructions. No interval is
excluded on an assumption that its body is unreachable.

## Evidence

* The production C++ table dumper must reproduce [the four-column
  registry](check/vm/ranges.tsv). Its second column is the assigned bit.
  [The Rust checker](check/vm/table.rs) compiles the actual engine lookup
  and generated table, verifies the gap-free partition and tests each of
  16,777,216 prefixes. It compares the complete table with the same registry.
* For each interval the executable checks lengths 1, 8, 16 and 24 at
  versions 16 and 17 and the preceding version of the gate, saturated at
  zero. The starting prefix is truncated to that length, padded on the
  right with zeros, then looked up again. One bit from 0xa00000 therefore
  chooses 0x800000 and costs 26 gas, even though ADD costs 18.
  The 9,072 observations include repeated controls. C++ supplies
  the table. Lean, Rattle and Rust independently evaluate these gates.
  An unassigned or disabled range costs 10. An enabled one charges
  10 plus the registered width even on truncation.
* [Lean](check/vm/Machine.lean) proves the guard and short instruction rule,
  then models the stack and implicit return of one ADD or MUL with
  unsigned 16-bit operands, a missing operand or a null. The numerical
  model uses naturals and assumes representability. The AnTT contracts
  check charges, outcomes and u32 arithmetic on u16 inputs. Depth and
  type classification in the Rattle driver is tested. Code 14 in the
  model maps to exit -14. Exception dispatch costs 50 extra and implicit
  return costs 5. The driver checks 96 rows against both native engines
  at each of versions 16 and 17. It compares the complete native effects
  and checks the code, stack, charge and commit decision against the models.
* Both engines run both frozen VM corpora through the TOS runner, requiring
  171,253 and 10,290 matches per engine without skips. These suites can
  overlap. The gate checks file digests. The VM source and registry are
  unchanged across the reviewed transaction revisions. Fixed binary tests
  are distinct from the source-level main lookup check.

## Reproduce

In the [elector environment](ELECTOR.md) also build
`ninja -C "$BUILD" test-vm-opcode-table`. Use the same build as
TRANSFER_CLI. Run

```sh
python3 check/vm/inventory.py | cmp - check/vm/coverage.tsv
check/antt.sh tvm
bazel build --define checked=off //tvm //tvm_replay
check/tvm-negative.sh
python3 check/round12.py --main
```

Version equality, truncation, exact gas and arithmetic mutants must fail.
The table does not certify instruction bodies, signed 257-bit bounds,
arbitrary continuations, nested exception handlers, cell operations,
variable gas or multi-instruction rollback. These remain R12 obligations.
The mapping between independent proof systems remains part of MAP.
