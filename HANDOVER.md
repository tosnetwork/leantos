# Round 9 · Session boundaries and progress

This model extends [fixed-session finality](FINALITY.md). A designated
boundary slot is agreed in advance. The authenticated block commits to
exactly one next roster, weight version and session. Old and new validator
indices have local meaning only. No overlap of the two rosters is needed.

## What Lean proves

In [Handover.lean](check/handover/Handover.lean), two authenticated views
of the same reachable old session at that slot yield identical histories
and successor descriptors under the round-eight fault bound. Earlier
finalized histories remain prefixes when the successor starts from that
history. Inside the successor, prefix safety requires its own safe
committee and reachable signing history. Messages tagged with a different
session or weight version fail the equality gate. We assume authenticated
tags, fresh descriptor identities, one agreed genesis and a trusted
mapping from the boundary to the new starting state.

After stabilization, assume arbitrarily late opportunities at unbounded
global slots. In each such window an online honest quorum can vote for the
same eligible proposal, respecting its locks and parent constraints.
Proposal delivery, notarization propagation and final vote propagation
each take at most D. Each voting phase schedules local work within W.
If the timeout is at least 3D + 2W, the notarization reaches quorum by
2D + W and final votes reach quorum by the deadline. The changing theorem
allows different committees and bounds per window. The observed theorem
requires the delivered final votes to occur in the authenticated signing
history. A one-member periodic example witnesses feasibility, a zero
timeout stalls, and a later window completes.

These are sufficient conditions. An insufficient window gives no
guarantee. The model assumes eligible opportunities recur and does not
derive leader fairness, delivery, persistence or correct scheduling from
client code. It does not prove that live processes always switch sessions.

## Reproduce

Run the following in the [pinned environment](README.md).

```sh
check/antt.sh handover
bazel build --define checked=off //handover //handover_replay
check/handover-negative.sh
python3 check/round9.py --main
```

The round-six C++ wide and portable and Rust certificate excerpts check
all eight prefix signer sets of two separate rosters with weights
[3,1,1] and [1,2,2]. Each is compared with Lean before projecting the
gates into the driver. Rattle uses its own quorum arithmetic.
The 18 Lean/Rattle windows cover missing boundary evidence, wrong anchor,
old and future tags, version mismatch, withheld votes, missing proposal,
slow delivery and work, maximum u32 delays, a short timeout and recovery
at equality. Each row starts from the same designated handoff. The last
two rows reuse the same proposal assumptions. They model consecutive
opportunities without carrying a client database.

The [AnTT contracts](handover/specs/Lib.antt) cover the tag and deadline
decisions. Inverting the weight check and excluding deadline equality
must fail separate postconditions. The executable uses a uniform timing
bound. The [decision maps](BRIDGE.md#function-inventory) check admission
and completion under the stated timing assumptions. Projecting a general
schedule and wiring in the certificate gates remain separate obligations.
Native code checks certificate weights only. The anchor, scheduling and tag decisions are
model comparisons, with no production network or production keys.
