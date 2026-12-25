# Quorum pilot · 2026-12-22

## Scope and statement review

The object under test is `quorum::quorum_threshold`. The arithmetic domain
contains all 2⁶⁴ possible unsigned inputs, including values inadmissible as
committee weights. No claim is made about admitting committees, the
`has_quorum` wrappers, or consensus as a whole.

| Rattle clause | Mathematical reading in Lean |
| --- | --- |
| `reached` | `2 * t ≤ 3 * q` |
| `least` | `3 * q < 2 * t + 3`, equivalent to `q = 0 ∨ 3 * (q - 1) < 2 * t` |
| `bounded` | `q ≤ t` |
| `reference` | `q = Simplex.threshold t` |

The argument and result are unsigned machine integers interpreted as naturals
in the clauses. Multiplication in the contract therefore cannot wrap. The
body only divides by the literal 3 and subtracts the quotient. The divisor
is positive and the quotient is bounded by the dividend. The function is
total under Rattle's execution assumptions and has no IO or mutable inputs.

Lean 4.37.1 checked `contract_iff`, `minimal_iff` and `independent_algorithm`.
Their reported axioms were `propext`, `Classical.choice` and `Quot.sound`.
AnTT checked the same spec file used by the crate without a cache, with the
native natural-number extension. Three declarations were accepted, including
`exact` and `least`, with zero holes. The compiler checked the library
theorem with its default arithmetic tactic. No additional axioms or unproved
modules are configured by LEANTOS. The correspondence above is a human-readable
review, not a machine-checked translation between proof systems.

## Replay

Use `check/verify.sh --main` following the [build instructions](README.md).
On this run the fetches called `origin/main` resolved to the second row.
To replay that row later use local clones whose remote-tracking refs have
the recorded values. The first row is pinned in the harness.

| TOS commit | RTOS commit | C++ 128-bit | C++ portable | Rust | Rattle |
| --- | --- | ---: | ---: | ---: | ---: |
| `9eb45461ccb653cf0ed8997ee13f62ec049ab392` | `aff10f52f35306bf772e2b2f951c2d7116a9a74d` | 94/94 | 94/94 | 94/94 | 94/94 |
| `f076bc6d556836f1dab542f93fa8ddccad82867c` | `44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc` | 94/94 | 94/94 | 94/94 | 94/94 |

In both runs the Lean generator reproduced the original 88 rows byte for
byte in both repositories. Extra inputs were 2⁶³ − 1, 2⁶³, 2⁶³ + 1 and
the three greatest u64 values. The SHA-256 digest of the sorted 94-row
Lean output was `cd0ebcc8cacf0d5fb1f1c549e5f3405f09f5f073ee9e474d376201b587a62de6`.

The deliberate `t / 3` mutant failed `reached` and `reference`. The original
passed before and after. Changed, missing, duplicate and extra rows each
caused exit 1, and the comparator accepted the restored table.

## Build and trust boundary

Tested with [tosnetwork/rattle at 3237c149](https://github.com/tosnetwork/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56),
Bazel 9.3.1, GCC 15.2.0, rustc 1.94.1 for the comparison helper and
Python 3.14.4 on x86-64 Linux. AnTT used the toolchain's pinned Rust nightly.
Bootstrap stages 4 and 5 compared equal. The upstream proof-enabled cat
example returned the input `hello`.

| Measurement | Elapsed |
| --- | ---: |
| Toolchain bootstrap from source | 2 h 25 min 48 s |
| First LEANTOS build including library proofs, after Bazel dependency analysis | 148.879 s |
| No source changes, warm Bazel server | 0.590 s |
| Equivalent edit extracting `let third = total / 3;` and returning `total - third` | 6.161 s |
| Restore original expression | 6.131 s |

These are individual wall times for the bootstrap and proof-enabled Bazel
builds, not compiler-only benchmarks. The edited build's Bazel profile
attributed 1.273 s to the library theorem and 3.179 s to the driver verdict.
Actions can overlap. The command was `bazel build --define checked=off
--profile=bazel-quorum-profile.gz //quorum //driver`. Here `checked=off`
disables reuse of packaged proof results, not checking.

| Artifact | SHA-256 |
| --- | --- |
| Bootstrapped compiler | `f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0` |
| Standalone AnTT | `ac477622e0bfdcc9ec1851b647978545afd563891396c81104e40e8c85eb9df2` |
| Driver executable and driver.verdict | `21a4ceb54d44aeeb1b00cd44ee5117750321aab53881b62954b998854fff4bbd` |

The verdict step ran on the Rattle driver. Its output bytes matched the
executable. The library's arithmetic contract does **not** specify the
driver's argument parser or printed decimal bytes. No independent kernel
recheck of the executable or proof of the end-to-end CLI output is claimed.
Rattle trusts the source-to-MIR frontend and relies on its execution model,
resources and proof checker. The bootstrap match is a reproducibility check.
None of these results verify either production client's machine code.

A separate directory populated from the staged source tree passed
`./check/verify.sh --main` in 179.15 s, including the negative checks.
It produced the same driver bytes and library theorem file (SHA-256
`c1fc359002dfb1e65b7ae3bc70d406c1e59b16462cb7c237159d592fee3a9225`).
