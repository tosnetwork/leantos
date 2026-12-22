# Verification on pull requests and main

GitHub Actions checks the eleven Lean modules, comparator failure controls
and native quorum on both events. This public job needs only the pinned
sources and Lean distribution. It has read-only permissions.

For the complete result look for **ratos/full on the exact commit**.
The other statuses report Lean, Rattle/AnTT proofs, C++/Rust comparisons
and negative controls. Missing, pending or failed full status means
verification is incomplete, even when the hosted job passed.

## Controlled run

The coordinator runs a reviewed SHA on a trusted machine. Public pull
requests cannot schedule their own code on that host. Do not attach a
persistent privileged runner to the public repository. The coordinator
has to be invoked separately for the reviewed PR head and the resulting
main commit. This is a manual approval boundary. There is no automatic
subscription to untrusted pushes.

Use the [toolchain](README.md#reproduce), [native source verifiers](BRIDGE.md),
[fee targets](FEES.md#reproduce), [transaction engines](TRANSFERS.md#reproduce)
and [pool archive](POOL.md#reproduce). Prepare the six environment paths
described there plus POOL_SOURCE and [both block tools](BLOCKS.md), [restart tools](RESTART.md) and [elector tools](ELECTOR.md). Fetch native main refs first.

```bash
# Run from the reviewed RATOS checkout. Supply its full SHA independently.
check/ci-full.sh "$APPROVED_SHA" "$NEW_DIRECTORY"
```

The second argument is a new directory outside the repositories. The
runner exports the approved tree into it and ignores untracked inputs in
the source checkout. Run only reviewed code, including the coordinator
scripts. To post aggregate statuses with the authenticated GitHub CLI,
pass `--publish` as the third argument. This option requires commit status
write permission. No logs, local paths or native material are posted.

The runner requires the eleven Lean modules, all eleven theorem artifacts,
the shared-expression and symbolic checks, native executions, comparator
failures, the 42 mutation failures and restoration. It checks
the receipt counts and records their digests. See `manifest`, `revision`,
`suite.log`, `controls.log` and `lean.log` in the output directory. Keep
them on controlled storage. A changed pin or input requires a new run.

For the evidence controls run `python3 check/ci-controls.py`. Missing
files, empty batches, missing outcomes, skipped work and a failed command
must be rejected. These are tests of the evidence checker. They cannot
supply evidence of actual proof execution.

## Reviewed native revisions

The original execution artifacts remain pinned. The additional TOS tree
73a5562b33e28f5251b13fcdd25ba332fc3c85ff with RTOS 44ef2486 is explicitly
allowlisted in check/native_scope.py. Compared with f076bc6d, the new C++
settlement header is used only by tests and formal harnesses. The CMake
change adds a separate test. No emulator, transaction, pool, fee or
consensus execution path changed. The new Lean vector printer imports
Transfer.Settle. Build that dependency and rerun the transfer oracle from
both trees, retaining the second set of receipts under transfer-main.
Pool execution still uses the pinned binaries and fixtures. This is
source review plus reuse of unchanged executors, not a second native
binary build. Reject any other revision pair pending a new review. The
clean native checkouts and the sibling repositories must agree on main.
