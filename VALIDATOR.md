# Round 2 · Simplex validator rules

Run `./check/verify.sh --main` with the [pinned tools](README.md#reproduce).
This runs both rounds. For the second replay alone, after building
`bazel build --define checked=off //validator //replay`, run
`python3 check/round2.py --main`. Replay alone omits the mutation checks.

[Source](validator/src/lib.rt) · [AnTT definitions](validator/specs/Lib.antt) ·
[Proof tactic](validator/proofs/Lib.antt) · [Lean statements](check/validator/Rules.lean) ·
[Replay](replay/src/main.rt) · [Harness](check/round2.py)

## What was checked

The fixed pair is [TOS f076bc6d](https://github.com/tosnetwork/tos/tree/f076bc6d556836f1dab542f93fa8ddccad82867c)
and [RTOS 44ef2486](https://github.com/tosnetwork/rtos/tree/44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc).
The second pass reads the fetched origin/main commits. At acceptance the
two pairs were identical. Count each case once.

| Input | Lean | Rattle | C++ | Rust |
|---|---:|---:|---:|---:|
| Single-slot decision logs | 2,800 | 2,800 | 2,800 | 2,800 |
| Parent certificate views | 2,811 | 2,811 | 2,811 | 2,811 |
| Signing observations | 4 | 4 | 4 | 4 |
| Phase/event pairs | 99 | 99 | — | — |

The compiler checks totality and return clauses against AnTT for every
typed input satisfying the stated bounds. The standalone AnTT run checks
the spec definitions. Lean checks its own statements. The
[decision maps](BRIDGE.md#function-inventory) check the four validator
functions on the documented inputs. The driver and the expression
translator remain trusted.

### Votes

Within a slot, kinds 0, 1 and 2 mean notarize, finalize and skip.
The caller supplies hash equality. Two skips are duplicates. Skip conflicts
with finalize and can coexist with notarize. Otherwise different hashes
conflict and equal hashes are duplicates exactly when kinds agree.
The return codes are 0 new, 1 same, 2 conflict. The two postconditions
check both argument orders. Lean's `conflict_iff` proves the case split
matches `Simplex.Conflict` for arbitrary hashes with decidable equality.

Lean regenerates the decision log and checks its bytes against both trees.
All sequences of lengths 1 through 4 over seven votes (three hashes per
non-skip kind and one skip) are replayed. Only new votes enter the history.
The adapter folds verdicts as base-three digits after a leading 1, preserving
every intermediate result. C++ runs DecisionIndex::check/apply from
signing-ledger. Rust uses decision_rule::may_sign_both with a fixture for
identity and history. Rattle proves the pair rule, with the fold tested by replay.

### Parents

`after` is the parent slot plus one, or zero for genesis. `first` is the first
unfinalized slot. A valid non-genesis parent is strictly earlier than the
candidate, so its successor fits u32. Reject (2) if the interval is invalid,
the parent predates the finalization boundary, or a different block is
notarized in the candidate slot. At a nonzero boundary require the last
finalized block. Beyond it require a notarization. Evidence 1 matches,
2 conflicts and 0 is absent. Missing notarization waits (1), conflicting
evidence rejects. An absent last finalized block at a nonzero boundary
is excluded by the fixture. Genesis ignores evidence.

`through` is the exclusive end of the consecutive skipped interval starting
at `after`, capped at the candidate slot. Return ready (0) only if no gap
remains. The Rattle driver computes this prefix from a mask, Lean checks
each bit and C++ reconstructs the pool's interval set. Lean's `ready_iff`
decomposes Simplex.ParentReady into a parent certificate and skip range.
`parent_zero` characterizes the executable oracle with the additional local
finality and occupancy guards. Relating a concrete certificate cache to
Simplex.System.State remains an assumption.

The corpus enumerates slots 0–5, first through slot + 1, legal parent
positions, both occupancy flags, applicable evidence and every gap mask.
It adds six invalid positions and nine u32 maximum-slot cases with gaps of
0, 1, 2, 31 and 32. C++ uses Pool::maybe_resolve_request with a simulated
promise. Its adapter maps the six entry precondition violations to reject
before calling the method. Rust uses parent_rule::parent_status.
The expected totals are 61 ready, 266 wait and 2,484 reject.

### Signing one decision

| Phase | Meaning | Normal event and destination |
|---:|---|---|
| 0 | Idle | 0 submit intent → 1 |
| 1 | Waiting for intent | 1 land → 2 |
| 2 | Intent on disk | 2 confirm → 3 |
| 3 | Intent known | 3 sign and submit signature → 4 |
| 4 | Signature pending | 4 land → 5 |
| 5 | Signature on disk | 5 confirm → 6 |
| 6 | Signature known | 6 release → 6 |
| 7 | Stopped, intent absent on disk | 1 late landing → 8 |
| 8 | Stopped, intent on disk | Only restart or wait |

Event 7 (unknown intent outcome) takes 1 or 2 to 7 or 8 respectively.
Event 8 (verified erasure) takes either waiting intent phase to 0.
Event 9 restarts from disk in 0, 3 or 6. Event 10 waits in place,
including when a signature write times out. Other requests return 9
(denied, never a persisted phase). There are 30 allowed and 69 denied pairs.
Rattle branches on events, AnTT lists transitions by phase. Separate clauses
check restart idempotence and restrict signing and release to phases 3 and 6.

Lean checks the table's guards and restart behavior. Given the single-decision
projection in `projects`, `gates` constructs imported Release steps for allowed
sign and release operations and checks when restart recovers a signature.
`release_safe` applies the imported storage and uniqueness theorems to reachable
signers. This does not show that every implementation step preserves the
projection, or model concurrent requests, signature identity or storage IO.

The native fixtures run the write/sign portion of C++ cast_our_vote and
Rust authorize_outcome. They replace storage, signer, network and codec
dependencies with deterministic doubles. The Rust excerpt omits the after_sign checkpoint,
the following liveness check (both fixture no-ops), signature
verification and serialization. A C++ write error and a Rust pending write
are compared only for their visible effects during that call. The two bits
record a signing attempt and release (broadcast in C++, successful return in
Rust). Success yields 3, intent failure 0, signer failure 1 and signed-write
failure 1. Neither native client exposes the nine-phase test interface.

## Negative checks and limits

Mutations allow a hash conflict, accept an incomplete skip interval or
release from phase 5. Each must fail a named return clause in a temporary
copy. The restored copy must build. The shared comparator rejects wrong,
missing, duplicate and extra rows. No live node, real keys or disk failure
injection are involved. The build compares the replay verdict with the
executed file. Independent backend verification and production equivalence
remain separate goals.
