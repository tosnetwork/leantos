# Round 8 · Prefix agreement in one session

This round is independent of block execution in round 7. It uses one fixed
weighted committee, an immutable parent function, persistent honest voting
decisions and authenticated votes. No cryptographic primitive is modeled.
The committee must satisfy Simplex.Committee.SafeFaults. In particular,
strictly less than one third faulty weight suffices.

## The theorem

[Finality.safety](check/finality/Finality.lean) takes two possibly different
views of final certificates in a common reachable signing state. Both
signer lists pass the [round-six gate](check/certificates/Rules.lean) at
the actual committee total. All listed signers voted for that candidate.
The views need not agree on delivery order. Choose the observation horizon
after both confirmations. The state records all votes ever signed by then.
Round-six quorum plus membership gives a certificate in this state.

The pinned Simplex.Protocol transition system allows arbitrary faulty
votes. Honest decisions are conflict-free. A final vote requires a
notarization. A notarization requires evidence for its parent and skip
certificates covering each intervening slot. The system's agreement
theorem gives ancestry. History lists every parent from the session root,
including notarized ancestors that were not individually finalized.
History uniqueness and induction on ancestry give list prefix in one
direction or the other. Missing ancestry is not treated as an empty
history. The proof is conditional on both complete histories.

The positive witness checks a reachable pair of consecutive finalized
slots with distinct signer lists allowed by the theorem. The example
uses the same three signers out of four. The boundary witness rechecks
the pinned three-member split at exactly one third faulty weight. Two
quorums of two share only the faulty signer. Each needs a notarization
and a finalization, with two signatures on each. The eight signed events
in the boundary replay yield incompatible one-element histories. This
is a counterexample outside the fault assumption.

## Executable projection

After the [toolchain setup](README.md#reproduce), run

```sh
check/antt.sh finality
bazel build --define checked=off //finality //finality_replay
check/finality-negative.sh
python3 check/round8.py --main
```

[The driver](check/round8.py) checks 13 traces and 241 signature attempts
at the pins and fetched tips. Unit-weight examples have three or four
members and two candidate branches. Slot 2 builds on slot 0 over a
skipped slot. Slot 3 extends slot 2. The actor may retry an early vote,
repeat a vote, lack a parent or skip certificate, or observe a fork.
The example recovery reconstructs decisions by replay from the start and
checks the prefix in a separate process, with repeated votes idempotent.
Disk durability and interruption during signing belong to round 10.

* Lean uses Simplex.Trace.allowed and checks valid after each update.
* Rattle combines the [proved approval guard](finality/src/lib.rt) with
  round-two conflict and parent rules and the round-six weight threshold.
  Inverting the notarization test must fail its guard postcondition.
* The C++ and Rust comparisons execute the same extracted production
  rules as rounds two and six, including both C++ arithmetic variants.
  A Python schedule adapter combines their tables on this finite domain.
  It is not a native consensus controller. Neither the host adapter nor
  the replay I/O has an equivalence proof to Lean.
* Compare index, permission, repetition, certificate availability and
  decision count on every event. Reject altered, omitted, repeated,
  extra and empty rows before the original replay.

The proof covers finite histories with arbitrary weights under its
assumptions. The tests cover selected schedules only. Finality across
sessions and eventual network progress are separate obligations.

## Numeric driver

[Ballot.lean](check/finality/Ballot.lean) connects the example driver
to the unit-weight Simplex trace. Given a header with one to four members,
a fault flag of zero or one and a u32 count, each attempted event supplies
a member index, kind below three, slot below four and branch below two.
Skips require branch zero. Ballot.exact characterizes successful reads
and their output rows. An unused suffix is allowed. Ballot.stream retains
the completed rows before a failed event. Ballot.complete also establishes
reachability from the empty log for a legal sequence.

The model starts from numeric arguments. Event identifiers are opaque.
It assumes the host can store the trace and emit the rows. It makes no
claim about authentication, network delivery or arbitrary voting weights.

Both CI paths run `sha256sum -c check/finality/driver.sha256` at the
repository root. Before changing a pin, compare command parsing, vote
classification, parent checks, unit thresholds and output order with
Ballot and repeat the existing round eight replay.
