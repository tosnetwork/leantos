# Verification on pull requests and main

GitHub Actions checks the six Lean modules, comparator failure controls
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
described there plus POOL_SOURCE. Fetch native main refs first.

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

The runner requires the six Lean modules, all six theorem artifacts,
the shared-expression and symbolic checks, native executions, comparator
failures, the 31 baseline mutation failures and restoration. It checks
the receipt counts and records their digests. See `manifest`, `revision`,
`suite.log`, `controls.log` and `lean.log` in the output directory. Keep
them on controlled storage. A changed pin or input requires a new run.

For the evidence controls run `python3 check/ci-controls.py`. Missing
files, empty batches, missing outcomes, skipped work and a failed command
must be rejected. These are tests of the evidence checker. They cannot
supply evidence of actual proof execution.
