# Round 10 · Recovery of signing decisions

[Restart.lean](check/restart/Restart.lean) imports the [round-two projection](VALIDATOR.md).
For one signer in one session, take any reachable state and any finite
continuation of Simplex.Release steps. Every previously published vote
remains in the release history with its exact stored signature. No later
release conflicts with it, and a second release of that vote uses identical
bytes. The reachability witness crashes after producing a signature,
retries the same vote and releases only the durable signature.

This assumes exclusive signing authority, an authenticated session and
identity, correctly serialized journal steps and recovery of durable writes.
A pending write may land before restart or remain absent. The projection
covers stopped phases and does not equate a timeout with a failed write.
It does not prove survival of simultaneous loss of both durable records,
or a refinement for all storage engines and concurrent actor executions.

## Observable checks

The 18 rows pair the nine phases with a retry or a conflicting request.
The Rattle driver calls validator::recover then restart::action. Lean uses
LEANTOS.step with event 9. The result is 0 for no decision, 1 to complete a
durable intent, 2 for existing bytes and 3 for refusal. The conflict flag
is supplied by the caller. Distinct compatible votes have separate entries.
A reversed conflict check must fail the AnTT decision postcondition.
The general theorem uses the protocol Conflict predicate. The
[decision map](BRIDGE.md#function-inventory) checks the recovered phase
and action using the supplied conflict flag. Deriving that flag from
driver inputs remains a separate assumption.

* C++ uses the production SigningLedger with the real file backend in
  [a test driver](check/restart/build.py) derived from test-signing-ledger.
  Its first process exits 77 after the reservation returns. Two subsequent
  processes reopen that directory, check the original sequence and refuse
  a conflicting decision. This checks the decision layer at phase 2.
  Nine decision-log restart scenarios and three window durability cases
  exercise actor recovery. The vote-journal test checks exact replay, a
  single intent retry and failed writes with a simulated session backend.
  Only the durable ledger test crosses OS processes here.
* Rust runs the existing isolated simplex child-process tests, using their
  test identities, in separate serial invocations. Seven vote and eight
  candidate cases match model phases 0, 2, 3, 4, 4, 5, 6 and optionally 6
  again after send. The cases check intent, signer return, durable bytes,
  publication, recovery and refusal. Six late-vote cuts additionally cover
  network handoff, certificate persistence, retirement and removal, using
  the native assertions. The write-wait tests exercise delayed and failed
  writes. The late lifecycle cases have no round-two phase equivalent.

The clients expose different test interfaces. The common comparison is
the decision to retry, recover or refuse where observable. Simulated
network delivery, storage acknowledgments and actor tests cannot establish
whole-node power-failure safety. No production validator data is used.

## Reproduce

Use the frozen TOS and RTOS checkouts in [CI.md](CI.md). The reviewed
settlement-only change leaves these native paths unchanged. Both revisions
rebuild the Lean projection. For a trusted existing Ninja build of TOS and
a fresh absolute output directory, run from this repository

```sh
mkdir -p "$RESTART_TOOLS"
ninja -C "$BUILD" test-signing-ledger test-decision-log-restart test-candidate-window-durability test-consensus
python3 check/restart/build.py "$BUILD" "$FEE_TOS" "$RESTART_TOOLS"
for target in test-decision-log-restart test-candidate-window-durability test-consensus; do
  cp "$BUILD/test/validator/consensus/$target" "$RESTART_TOOLS/"
done
(cd "$FEE_RTOS" && cargo test --locked -j6 --release -p simplex --lib --no-run --message-format=json) > "$RESTART_TOOLS/build.json"
cp "$(jq -r 'select(.executable!=null and .target.name=="simplex")|.executable' "$RESTART_TOOLS/build.json")" "$RESTART_TOOLS/simplex"
(cd "$RESTART_TOOLS" && sha256sum -c -) < check/restart/tools.sha256
export RESTART_TOOLS
check/antt.sh restart
bazel build --define checked=off //restart //restart_replay
check/restart-negative.sh
python3 check/round10.py --main
```

The digests identify approved coordinator binaries, including the test
driver. Paths and compiler options can affect them. Independently review
rebuilds before changing pins. Omitting RESTART_TOOLS runs model checks
only and fails full evidence validation.
