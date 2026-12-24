# Round 6 · Weighted certificates and final votes

For one fixed committee, session and slot, can two sets of final votes
support different candidates? Under the exact fault bound and the
honest-signing assumption below, [Lean proves agreement](check/certificates/Rules.lean).
The independently executable certificate gate checks the claimed signers
and their weight before signature verification. Passing that gate alone
does not establish an authentic certificate.

## Conditions

Write T for the sum of positive committee weights and Q for ceil(2T/3).
T is positive and at most floor((2^64 − 1)/3). Signer indices identify
the same committee members on both sides. The protocol supplies the
correct T. The model assumes votes are authenticated and bound to the
intended session, slot, vote kind and candidate when using the safety
theorem. An honest member signs at most one candidate's final vote there.

Two quorums share weight at least 2Q − T. If Byzantine weight F is
strictly below that bound, they share an honest signer. In particular
3F < T suffices. For T = 3 and F = 1, two weight-2 quorums could share
only the faulty voter. Equality cannot replace the strict safety bound.

Availability has a different boundary. Let D be delayed honest weight,
disjoint from F. If 3(F + D) ≤ T, all timely honest weight suffices
when it votes for one candidate and reaches the verifier. For T = 3,
F = 0 and D = 1, exactly two votes of unit weight suffice. This is a
conditional weight guarantee. Neither eventual agreement on a proposal,
network delivery, multi-slot chain finality nor validator rotation is proved.

## Correspondence review

| Rule | Lean | Rattle and AnTT |
|---|---|---|
| Signer admission | Require a duplicate-free list, in-range indices, positive selected weights and a capped total. Sum by visiting each committee member once. | [add](certificates/src/lib.rt) checks index, membership flag, weight and remaining room. The contract fixes the verdict, exact increment, cap and unchanged accumulator on failure. |
| Numeric threshold | `exact_gate` links a positive even result to admission and 3S ≥ 2T. `correspondence` identifies the executable tally with the imported Simplex weight. | `enough` subtracts floor(T/3) from T. Its postcondition uses products of natural numbers for arbitrary u64 inputs. |
| Honest intersection | `quorum` and `agreement` use the production specification's [Quorum.honest_overlap](https://github.com/tosnetwork/tos/blob/f076bc6d556836f1dab542f93fa8ddccad82867c/formal/lean/Simplex/Quorum.lean). | [AnTT intersection](certificates/specs/Lib.antt) takes inclusion-exclusion as a premise. The first bit of `bounds` computes the exact fault condition. |
| Timely votes | `available` proves sufficiency given admitted votes and a bound on missing weight. `margins` checks the two arithmetic tests. | AnTT proves the quorum inequality. The second bit checks the remaining weight against the threshold. |

The [decision maps](BRIDGE.md#function-inventory) check insertion,
threshold and bound decisions given the specified prefix and weight facts.
[Replay](certificates_replay/src/main.rt) performs the index lookup and
history scan, rejects the whole row after any error, and continues checking
after reaching quorum. Those operations, parsing and result encoding are
covered by tests. The Rattle function proofs do not extend to that driver,
the native implementations, the compiler backend or the signing protocol.

## Native comparison

[The harness](check/round6.py) builds source excerpts at the revisions
in [round2.py](check/round2.py), then repeats on fetched main with
`--main`. At acceptance the revisions matched. Count the inputs once.

* [C++](https://github.com/tosnetwork/tos/blob/f076bc6d556836f1dab542f93fa8ddccad82867c/validator/consensus/simplex/certificate.cpp#L21-L44)
  uses the actual accumulator and quorum header in wide and portable modes.
* [Rust](https://github.com/tosnetwork/rtos/blob/44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc/rtos/simplex/src/certificate.rs#L435-L477)
  additionally rejects excess length before scanning. The session accessor,
  threshold helper and block arithmetic are taken from the same revision.
* The adapters supply typed indices, committee lookups, placeholder
  signatures and error reporting. They stop before signature checks and
  expose the sum S on both numeric outcomes. Zero denotes invalid input,
  2S + 1 insufficient weight and 2S + 2 sufficient weight. The cap keeps
  both encodings within u64. Only the final verdict and applicable sum
  are compared. Native error order and text may differ.

All four parties matched on 6,536 rows. There were 4,902 invalid rows,
1,048 below threshold and 586 sufficient. Seven small committees cover
every ordered index sequence of length zero through n + 1 over indices
0 through n, plus the maximum u32 index. Three eight-member committees
cover every subset in ascending and descending order, avoiding duplicate
rows. Four deliberately inconsistent fixtures exercise checked addition
with zero, over-cap or overflowing input outside committee admission.
The model-only 367 rows test fault and delay boundaries up to the cap.

## Reproduce

Use the [pinned toolchain](README.md#reproduce) and fetch origin/main
in the sibling tos and rtos repositories. The full local suite runs with
`check/verify.sh --main`. For this round alone run

```bash
check/toolchain.sh
check/antt.sh certificates
bazel build --define checked=off //certificates //certificates_replay
check/certificates-negative.sh
python3 check/round6.py --main
```

Seven temporary edits change index bounds, duplicates, positive weights,
cap equality, quorum equality, honest overlap and timely weight. Each must
fail a named return clause before the original is restored. The shared
comparator rejects changed, missing, duplicate and extra rows in separate
processes. The GitHub quorum smoke test does not run this full suite.
