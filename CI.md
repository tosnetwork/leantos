# Verification on pull requests and main

GitHub Actions checks the 203 Lean modules, comparator failure controls
and native quorum on both events. This public job needs only the pinned
sources and Lean distribution. It has read-only permissions.

The [queue acceptance checks](BLOCKS.md#queue-acceptance-and-receipt-identity)
add 17 reports on ledger checks, receipt positions and separate accounts.
The [half-value reply check](BLOCKS.md#half-value-replies) adds 14 reports
on the quote, queue transitions and a fresh input after a shortfall.
The [ordered forest checks](CELLS.md#ordered-forests-and-structural-output)
add 54 reports across six modules within this total.
The [paired restart model](RECOVERY.md#paired-restart-observations) adds
nine reports within this total.
The [paid body checks](TVM.md#paid-bodies-and-direct-exceptions) cover
six declarations about decoding, stack effects and exceptions.
Seven [row replay modules](CELLS.md#row-replay-and-reference-counts)
account for 43 reports in the same inventory.
The [finite counter model](CELLS.md#finite-reference-count-tables)
adds 19 reports for array bounds, repeated references and release.
The [indexed body check](CELLS.md#indexed-body-bytes) adds five reports
for index decoding, cache bits, counters and truncation.
The [complete frame check](CELLS.md#complete-indexed-frames) adds eight
reports on headers, row reconstruction and frame boundaries.
Eleven [first frame reports](CELLS.md#first-indexed-frame-and-remainder)
cover the consumed length, header variants and incomplete suffixes.
The [reader without an index](CELLS.md#first-frame-without-an-index) adds
fourteen reports and reuses one new header lemma for both formats.
The [root traversal](CELLS.md#reachability-from-all-declared-roots) adds
eleven reports on reachability, reference counts and shared slots.
Ten [checked stream reports](CELLS.md#counted-streams-of-checked-frames)
cover counted reads, suffixes and repeated rewrites.
Thirteen [resumed stream reports](CELLS.md#resuming-partial-checked-streams)
cover retained bytes and incremental delivery across arbitrary finite chunks.
Eleven [buffer reports](CELLS.md#buffer-limits-for-checked-frames)
bound the retained prefix and show when the unread suffix can grow without limit.
Seven [packet handoff reports](CELLS.md#single-packet-handoff)
check one pending slot, matching receipts and event splits.
Six [shared path reports](CELLS.md#shared-paths-after-renumbering)
cover slot mappings and observations. One [repeated read report](RECOVERY.md#repeated-reads-after-renumbering)
applies the view to a snapshot scan.
Eight [snapshot projection reports](RECOVERY.md#snapshot-projection)
cover ordered rows, duplicate reads and first inclusion under a common catalog.
Five [pending queue reports](RECOVERY.md#pending-queues)
cover ordered dictionary reads, load success and failure, and repeated scans.
Eight [state position reports](RECOVERY.md#full-shard-positions)
distinguish state and identifier prefixes and preserve queue observations.
Seventeen [restart reports](RECOVERY.md#applied-successors-and-session-writes)
cover traversal, stopping and the logical effect of repeated metadata writes.
The audit checks the Lean models. The native databases and logs stay local.
The [cell replay commands](CELLS.md#numeric-cell-replay-commands) add
98 reports for word operations, layouts, framing and numeric dispatch.
The [block command](BLOCKS.md#block-replay-arguments-and-output) adds 34
reports on account history, argument decoding and printed output.
The [fee burning proof](BLOCKS.md#masterchain-fee-burning) contributes
16 reports, including separate rounding of imported fees.
The [blackhole credit model](BLOCKS.md#blackhole-credits) contributes
nine more reports for accumulation and balance preservation.
The [inbound credit projection](BLOCKS.md#inbound-blackhole-amounts)
adds nine reports for ordinary internal messages.
The [transaction fee handoff](BLOCKS.md#ordinary-transaction-fee-handoff)
adds six reports for bounded account paths.
The [account interleaving](BLOCKS.md#account-interleaving)
adds nine reports for multiple account visits.
The [transaction links](BLOCKS.md#transaction-links)
add seven reports for time intervals and account state continuity.
The [decoded transaction projections](BLOCKS.md#decoded-transaction-projections)
add seven reports for common inputs and balance continuity.
Nineteen [code page reports](TVM.md#selecting-code-pages) cover finite
page selections, fee boundaries and explicit returns.
Thirteen [fetch reports](TVM.md#implicit-jumps-and-cell-loads) and twelve
reload reports cover ordinary reference chains and repeated loads.
Fourteen [shuffle proofs](TVM.md#programs-of-single-byte-shuffles)
cover program depth, stack positions, gas and failure order.
Nineteen [bitstream proofs](TVM.md#shuffle-programs-at-bit-boundaries)
cover mixed instruction widths, charges and truncated exchanges.
Twelve [streaming proofs](TVM.md#first-stopping-instruction-in-a-shuffle-stream)
cover early exits and partial final instructions.
Eight [shuffle batch proofs](TVM.md#metering-decoded-shuffle-plans)
cover depth, instruction charges and outcomes for decoded plans.
Seventeen [shuffle decoder proofs](TVM.md#reading-mixed-shuffle-instructions)
connect valid byte streams to plans, metering and prior bit execution.
Nine [shuffle fault proofs](TVM.md#pricing-an-invalid-shuffle-fetch)
cover token execution, failure precedence and selected fetch charges.
Fifteen [raw shuffle proofs](TVM.md#reading-raw-shuffle-bits)
connect bit-level scanning to encoded prefixes and priced suffixes.
Twenty [exchange operand proofs](TVM.md#reading-a-complete-exchange-operand)
cover complete operand validation, failure charges and suffix behavior.
Fifteen [stepwise shuffle proofs](TVM.md#stopping-before-an-unsupported-suffix)
cover early failures and the exact depth and gas needed to reach an
unsupported suffix.
Ten [transit proofs](BLOCKS.md#one-message-in-transit)
cover forwarding fees, account handoffs and marked returns.
Eight [single-account proofs](BLOCKS.md#delivery-to-the-sending-account)
cover self-delivery, refunds and fees.
Seven [retry proofs](BLOCKS.md#insufficient-balance-and-another-self-send)
cover insufficient balance, later credit and path composition.
Fourteen [queue reports](BLOCKS.md#interleaved-self-transfers)
check ordered consumption and accounting across independent self-transfer traces.
Nine [return proofs](BLOCKS.md#return-after-a-failed-internal-transaction)
cover failure decisions, outgoing value and the sender handoff.
Twelve [variable record checks](BRIDGE.md#variable-record-boundaries)
cover framing independently of command evaluation.
Seven [outstanding message checks](RECOVERY.md#outstanding-messages-after-restart)
use the same paired restart history.
Twenty [payment checks](RECOVERY.md#payments-across-paired-reads)
cover paired reads, stale entries, visit order and fees.
Six [visit checks](RECOVERY.md#checking-the-visit-condition) derive the
interval condition from per-block queue observations and ledger entries.
Nine [label checks](RECOVERY.md#payments-for-distinct-imports) relate
counted imports to separate transactions in the same block and ledger.
Six [receipt checks](RECOVERY.md#receipt-sources) derive the source map
and uniqueness of credits from checked transaction rows.
Three [prefix proofs](RECOVERY.md#payment-prefixes-after-restart)
split those rows at the earlier ledger length and exclude repeat credits.
Seven [repeated read proofs](RECOVERY.md#repeated-payment-reads) check
adjacent receipt snapshots and track new transactions and fees.
Ten [fee carry checks](RECOVERY.md#validator-fees-across-restarts)
cover first inclusion, matching shard fees and resumed read intervals.
Seven [catalog proofs](RECOVERY.md#deriving-the-first-inclusion-catalog)
cover descriptor order, state continuity, account flows and resumed fees.
Nine [value flow proofs](RECOVERY.md#bounded-value-flow) check bounded
sums, validator balances and both chains of the inclusion catalog.
Seven [amount proofs](RECOVERY.md#mint-and-burn-amounts) relate native
mint and burn fields to net collection and the validator fee balance.
Nine [queued value proofs](RECOVERY.md#queued-native-value) connect
block balances to sends, removals, final receipts and their fees.
Eight [queue history proofs](RECOVERY.md#queue-history-and-final-receipts)
relate distinct message keys and complete parcel matches to settlement.
Six [ledger reopening proofs](RECOVERY.md#reopening-a-ledger-while-queues-drain)
cover checkpoint stability, queue removals and additional credits.

The [intake proofs](BLOCKS.md#old-messages-in-two-consecutive-admission-phases)
contribute 33 declarations. Both the hosted audit and the round 7 driver
check the same named inventory using Block and the pinned Transfer.Rules.
The intake model needs no additional native corpus.

The [plain send audit](check/trials/README.md) checks 12 additional Lean
theorems and compares 17,740 intermediate and final rows with the pinned
C++ and Rust settlement functions. These declarations and the compound
stack declarations are counted separately from the 203 modules.

The hosted [compound stack audit](check/compound/README.md) separately
checks 163 Lean declarations, including 68 on dynamic stack and tuple
commands, fourteen mutable helper and dispatch reports in a separate module, and a pinned transcript for 40,899 compound requests.
The private suite also checks fifteen mutable helper and dispatch maps with AnTT.
The hosted audit runs on the checkout before the 203-module check.
Rattle executable and native stack comparisons are available locally
through the audit's optional arguments.

The [extension pair audit](check/extensions/README.md) checks another
68 Lean theorems, seven Lean maps, 19 false assertions and 19,292 public rows.
The hosted job uses the same pinned public TOS object already fetched for
round 2 to reconstruct all 14 plans. It also checks 25 synthetic
repeated-read rows. Neither native VM nor the Rattle compiler runs in
this hosted step. Its declarations are separate from the 6,406 in the
203 modules.

The Lean runner checks seven additional
[integer conversion reports](CELLS.md#integer-conversion-checks)
after CellWords. They are separate from the main inventory. The full
runner uses `python3 check/ci-lean.py --byte-antt` and requires exactly
one success line for all four AnTT maps and their mutations.

Hosted controls check the [function inventory](BRIDGE.md#function-inventory)
against the current Rattle sources, proof manifests and decision tables.
The full suite also requires the inventory receipt and the separate
kernel checks. A successful inventory alone establishes coverage only.

For the complete result look for **leantos/full on the exact commit**.
The other statuses report Lean, Rattle/AnTT proofs, C++/Rust comparisons
and negative controls. Missing, pending or failed full status means
verification is incomplete, even when the hosted job passed.

The hosted job runs on pull requests to any base branch, including
stacked changes that target another pull request's branch. Pushes run
it only on `main`. For an existing pull request with no run, use
`gh workflow run ci.yml --ref "$head_branch"` and verify the run's
commit against the pull request head before counting the result.

The controlled suite also requires the [slice window VM](TVM.md#reproduce)
under LEANTOS_MAIN_TOOLS. It checks the executable digest and compares
22,520 window, 18,232 prefix, 8,902 read, 38,264 slice load and 47,148 integer load
results per client. Builder space checks add 62,674 comparisons and
builder stores add 48,912. Integer stores add 73,168 and inline stores
and repeated bits add 72,910. ENDXC adds 13,792 and code constants add
21,210. Initial returns, calls, jumps and selection add 16,052.
Referenced transfers, residual code and bit jumps add 24,788.
Argument counts and captured callers add 54,182.
Uncaught exceptions add 49,880. Projected loops add 100,728.
Control register operations add 97,852 including c4 and c5 hash checks.
Composed returns, exit hooks and dictionary dispatch add 152,408.
Variable integer reads and writes add 28,976. Debug and code page
instructions add 214,828. TRY and TRYARGS add 111,492. Binding
continuation arguments, converting slices and splitting the return
stack add 158,044. Storage statistics add 65,920.
Gas and commit programs add 39,776. Parameter reads add 28,512.
Global variable operations with tuple readback add 9,558. Message
address operations add 26,112 matching executions per client. A separate
check requires 648 specific address store disagreements across both versions.
Dictionary wrappers add 12,576 matching calls per client. Signed
division adds 55,088. Configuration queries add 5,472.
Dictionary reads, removals and dispatch add 28,628.
Dictionary writes add 32,376.
Prefix, constant and subdictionary operations add 29,530.
VM output actions add 2,902 and child calls add 3,788.
Seed and digest operations add 6,596 and public operations add 10,496.
BLS public fixtures add 1,540 and the PQ and Poseidon2 examples add 252.
Checkpoint programs add 5,152 calls per client and 20 Lean properties.
Nested TRY adds 94,728 calls per client and 22 Lean properties.
Nested REPEAT adds 28,908 calls per client and 20 Lean properties.
Initial gas credit adds 27,648 calls per client and 34 Lean properties.
The [signed gas replay](TVM.md#compiled-gas-state-excerpts) checks 13,824
field rows per compiled excerpt and six source edits separately from
the Rattle script mutations.
Separate checks reproduce all 964 quiet
builder discrepancies, 9,436 integer store discrepancies, 16 operand
priority differences and 84 ENDXC differences in [TVM.md](TVM.md#evidence). The proof check
requires all 15 integer store, 16 bit store, 16 ENDXC, 16 data push
and 17 initial control flow theorem names plus all 16 referenced control
flow, 20 argument flow, 14 exception flow, 16 loop, 16 register and
20 exit flow properties, 16 variable integer, 18 code page, 18 catch
flow, 20 closure, 20 storage statistics, 20 gas flow, 20 parameter read,
20 global register, 20 address, 20 dictionary wrapper, 20 division and
20 configuration and 20 each for dictionary reads, writes and prefix operations. Actions, child calls, digest, public operations, BLS and extension fixtures add 20 theorems each.
The [seed update proof](check/vm/SeedContext.lean) adds 34 declarations
for variable tuple lengths, signed scaling, errors, short parameter
tuples, repeated SETRAND writes and gas boundaries.
The [digest input proof](check/vm/DigestInput.lean) adds 66 declarations.
These cover cell loads, byte charges, cache transitions for consecutive
SHA256C calls, and HASHEXT input order, gas and result placement.
The [integer store comparison](check/vm/StoreOrder.lean) adds seven
declarations about conversion order, observable errors and gas.
The same module adds five proofs about duplicated builder operands,
quiet link failures and the cost of reading back a returned builder.
Eleven more declarations compare the two fixed bit stores with STSAME
on arbitrary modeled stacks, including first unpaid charges.
The native checks use the same VM build with the D722 fix from RTOS #344.

[The CP0 evidence index](TVM.md#evidence-by-interval) checks the Machine
proof names and links all assigned ranges to family-level model evidence.
Hosted controls exercise fifteen rejection paths. The controlled audit
also requires exactly one complete native line per VM replay group and
per group of known VM differences.

## Settlement expressions

The [printer audit](check/printed.py) imports Transfer.Settle and
Transfer.Printed from TOS f7340282d42d2501d664015b536f65c92042161b.
Fetch that commit into the sibling tos checkout before running
`python3 check/ci-lean.py`. It requires the same Transfer.Rules bytes as
the transfer checks. Regenerate settlement.h and settlement.rs in memory
and compare them byte for byte with formal/rules in that commit.

[Expressions.fileRule](check/printer/Expressions.lean) proves that every one
of the ten rule bodies occurs as an emitted line and has a derivation with its mathematical
value in the target expression grammar for both languages. Parameter
names must be distinct and indices in range, checked for the entire
inventory. The environment binds names to the supplied positional
arguments. Inputs and evaluated arithmetic must fit unsigned 128 bits,
subtraction must be nonnegative and division needs a nonzero divisor.
Only the selected branch is evaluated. For example, callers must guard
the share rule when the per-cell cost is zero. Ten input lemmas establish
these conditions for individual rule calls under the ranges listed in
Expressions.lean, including the guard on the divisor and the ordering
for subtraction. Proving that callers always supply these ranges
remains a separate production obligation.

The grammar uses the literal and conditional spellings of each language,
with Lean decimal rendering. The theorem gives a derivation. It assumes
the real parser and type checker assign that derivation's meaning.
Uniqueness of parsing, the surrounding function declarations, compiler
output and the deployed node remain outside this proof. File comparison
checks the declarations only for this pinned snapshot.

Three additional controls in the Lean job compile changed printers in
a temporary directory. Reversing C++ branches, negating the Rust
condition and changing addition to subtraction must break the matching
proof. The original module is rebuilt before the final axiom audit.
These checks run separately from 401 script mutations,
including the standalone quorum case.

### Attempt and finish

The candidate at 8498c70b64f95099243a2f862ee83d38ae527be9 adds four
rules. Fetch this TOS commit as well. The check requires identical Rules,
Settle, Conservation and printer implementation bytes. Both printed files
must match this second commit. The earlier mutations apply to the shared
printer. Replay the twenty expression proofs over the expanded inventory
and count each theorem once. Both runs check the ordered rule names.

[Eight more results](check/printer/Attempt.lean) fix the fourteen names,
bound sum, message size, total size and answer, exclude overflowing sums
and check reported and ignored refusal codes. Size and usage arguments
are unsigned 64-bit values. Sums must fit in 128 bits. The answer flag
is at most one. These are conditional per-call results on a pinned
candidate. They do not certify production call sites or deployment.

## Division and settlement

[Division.lean](check/printer/Division.lean) checks eleven results against
the expanded printed rules. The C++ harness chooses zero when the price
is zero. The guarded result proves that choice preserves the allowance.

The Rust checks split the division from its caller. The mathematical
interface follows `formal/kani/src/settlement_proofs.rs` at cd19d577.
The correspondence to those Rust harnesses is reviewed manually.
`ShareCheck` states the quotient harness conclusion on generated inputs.
`Trace` records the caller's result and the sensitivity check over every
alternative u128 share. Its last field assumes a nonzero recorded divisor
comes from an actual call returning the recorded answer. This links the
stand-in to the pure division function. A failed division mapped to the
u64 maximum could not satisfy the quotient bound on a required call.

For a cell price below 2^48 and a limit at most 8192, funds short of
the price of the limit have a unique quotient in the generated range.
The proof bounds the products, reconstructs the dividend and uses the
actual quotient as the alternative share. If changing the answer matters,
both recorded arguments must match. Free cells and sufficient funds
need no quotient. A natural division witness and a concrete upper edge
exercise the premises. Replacing the allowance in the printed trial
then gives the same settlement, including refusals. With message cells
within the limit, its observable outcome equals `Transfer.send`.

Run `python3 check/ci-lean.py` as above. Four controls must invalidate
the intended proofs when the limit is increased, a remainder equal to
the divisor is allowed, either recorded argument alone suffices, or
the fee split uses the message value. The clean file is checked last.
The Lean job does not execute Kani or ESBMC, verify the Rust or C++
compilers, or show that every caller satisfies the machine bounds.

## Layout selection and publication

[Layouts.lean](check/printer/Layouts.lean) uses the reader trace from
Division and the printed attempt rules at 8498c70b. Eleven results cover
the domain of the read budget, selection of the first terminating layout,
the resulting action book and code, and conservation when firstFrac is at
most 65536. The selection theorem works in both directions for any finite
list. A prefix with no end can be dropped without changing the result.
An exhausted list returns no end. A refusal deducts the fine once, emits
no message and increments the skip count exactly when requested.

The projection to Transfer.send requires the selected non-root size to
match the send, the individual limits to hold and no total-size refusal.
An individual size violation implies refusal 40. The examples also cover
refusals 37 and 47, an ignored error, exhaustion and a successful retry.
The Lean runner changes the size test, omits root bits, stops at a retry,
charges for a retry and drops the ignore flag in separate runs. Each must
invalidate both the corresponding universal proof and an evaluated example.

This is a theorem about natural-number expressions. It assumes the reader
trace and treats layout order, measured sizes and packing as inputs.
Exhaustion, native exception handling and rollback still need separate
evidence for each production caller. This check does not establish that
the two implementations choose the same layout.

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
described there plus POOL_SOURCE and [both block tools](BLOCKS.md), [restart tools](RESTART.md) and [elector tools](ELECTOR.md) plus the [CP0 table dumper](TVM.md) and [codec binaries](CELLS.md). Set RECOVERY_TOOLS to the combined directory of [reviewed RocksDB adapters](RECOVERY.md#native-storage) and [native startup fixtures](RECOVERY.md#native-startup), including the Rust offline validator. Set RECOVERY_VALIDATE only when that executable is stored separately. Fetch native main refs first.

```bash
# Run from the reviewed LEANTOS checkout. Supply its full SHA independently.
check/ci-full.sh "$APPROVED_SHA" "$NEW_DIRECTORY"
```

The second argument is a new directory outside the repositories. The
runner exports the approved tree into it and ignores untracked inputs in
the source checkout. Run only reviewed code, including the coordinator
scripts. To post aggregate statuses with the authenticated GitHub CLI,
pass `--publish` as the third argument. This option requires commit status
write permission. No logs, local paths or native material are posted.

The runner requires the 203 Lean modules, all fifteen theorem artifacts,
the shared-expression and symbolic checks, native executions, comparator
failures, the separate quorum failure, 391 other shell mutation failures,
nine extension pair mutations and restoration. It checks the receipt
counts and records their digests. See `manifest`, `revision`,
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

Four additional TOS trees are accepted for this same execution scope.
The printed-rule tree at dbf90259 adds Transfer.Printed after Transfer.Settle.
The attempt tree at 93f39174 also requires Transfer.Conservation and
Transfer.Attempt before Transfer.Printed. The adapter and dispatch fixture trees combine
that same attempt with d2f5007ec and 05ff1e36e respectively. Both headers
are still isolated from node execution. Check the full tree IDs in check/compare.py
before reusing any executable. Neither a matching import nor a descendant
commit is sufficient. Review a production call site separately and rebuild
its affected executables. The Rust tree and executable checks still apply.

The RTOS printed proof at 9caeffea changes only the formal workflow,
documentation, source pin, Kani harness and generated rule. The transfer
inputs included by the examples are unchanged. The tree b407024d reuses
the reviewed 03b6288e tools. Its combination ed793283 with 190ae69f
reuses the latter's width-corrected tools. Place the existing binaries
under the new full tree names in LEANTOS_MAIN_TOOLS and CODEC_TOOLS.
Check the same hashes for all three tools and retain the 1,984 historical
width differences only for the old reader. Neither change authorizes a
different node implementation.

The [minimum cell-data check](CELLS.md#minimum-cell-data-in-a-complete-frame)
adds 1,152 complete frames to round 13. The proof receipt requires exact
Rattle and Lean output for each case. The native receipt follows the
ordered transcript check for each pinned codec. Only the historical
digests listed in `check/cells/minimum.py` use the former length rule.
Hosted controls reject incorrect boundary results, missing or extra
rows, changed order and missing evidence for either gate.

[Canonical readback](CELLS.md#whole-frame-readback-after-normalization)
adds 18 Lean results and 24 source/output pairs. The model gate checks
all 48 structural normalizations, including the six outputs refused
at the whole-frame gate. Each pinned codec must match the ordered
replies under its reviewed size rule. Hosted controls reject changed
predictions, truncated or reordered bytes, incorrect root order,
normalization digests, canonical flags and missing receipts.

The RTOS BOC reader at 3de95d49 requires rebuilt executors and codec.
Its tree 4d487516 and the combined tree fc684c2c with 9caeffea share
the three binaries only after comparing the six formal-only files above.
Build codec_conformance alongside the executor examples. Both reviewed
codec entries must yield zero differences across all 24,153 inputs,
including the legacy width and Merkle child cases. The pinned historical
disagreements are described in [CELLS.md](CELLS.md). The additional
[reader adapters](CELLS.md#storage-and-compressed-reads) live in
`$CODEC_TOOLS/readers`. The native gate requires both binary digests,
1,170 ordered root comparisons, 1,170 matching improved packet pairs
and 9,360 decompressions. Hosted controls check source pins and reject
changes to receipt counts, root order, depth, digest and packet tags.

For the RTOS series based on d5215f22, verify the first five candidates with
`git merge-tree --write-tree d5215f22 <commit>`. The keys in both
manifests are full trees. The first two rows add only a manager test
and the formal files above. Build the remaining rows separately with
`cargo build --release --locked -p rtos_executor --example txn_execute
--example block_conformance --example codec_conformance` using Clang
and a fresh target directory for each tree.

| Commit | Tree prefix | Executor inputs |
|---|---|---|
| 4965c5f0 | 6047f73b | unchanged from d5215f22 |
| 77bdb248 | 315e3b6f | unchanged from d5215f22 |
| 9bbc9e0e | 88ecc5b9 | account storage accounting |
| 6ede2f5d | f0ddf323 | deleted account debt |
| 5529ed26 | d8334996 | ordinary and tick-tock processing |
| cd19d577 | a0ac36af | separate send proof branch on 315e3b6f, rebuilt with settlement |

The last row is the full tree of cd19d577. It is independent of the
three preceding production changes. Do not reuse its digests for a
combination with any of them.

For the C++ adapter and dispatch fixture after 792fab62 use
2c871883 (91c6c4d8) and 8261a870 (2d5e6586). Both reflect the updated
coverage documentation. The checked total action fee replaces
the previous test expression. The fixture has no production callers.
A different merge order or changed source yielding a different tree
requires a fresh comparison before native execution.

### RTOS send series after the packet reader changes

The packet reader changes at d183c2ca affect cell and BOC code.
Build the three native tools separately for that commit (tree afc4ef26)
and its merge with 967f5001 (tree 62d1f112). The latter is a preview
of the send adapter. Do not use artifacts from the earlier reader.

The rows below are integration previews on d183c2ca, in order.
Merging each head directly into d183c2ca must give the same tree as
merging it after its predecessor. Compare each full tree with 62d1f112.
Only formal/ and .github/workflows/formal.yml may differ for tool reuse.
Check all three hashes against both registries and replay each entry.
Short IDs here are for navigation. The registries use full tree IDs.

| Proof head | Resulting tree |
| --- | --- |
| 148d15d9 | ad31a2ee |
| 5f79d012 | 9cadeb47 |
| d127bbd3 | d5dc5de3 |
| 82bae422 | 931127f1 |
| a953cb5e | af4e2b13 |
| b5e5af14 | e8fa65c2 |
| 94b79594 | 373f828b |
| 4ea60e80 | 632db9d7 |
| 47ff0aeb | 2282b5f5 |
| 42aa7712 | 0315ee48 |
| e6878f2e | 64d4675d |
| 0a0e5638 | 33a66252 |
| 1abfda8d | 2b3f4851 |
| ea5c07f2 | 55735baa |
| 0d2df5b1 | 785f0431 |
| 42d7c1af | 6708132e |
| 92b53152 | 9cd5f666 |
| 23efea41 | 5ea4bb6b |
| 00dd0917 | 605dcea8 |
| c0084462 | ecb39faf |
| d684676b | 2c183818 |
| 83f9e264 | face2ffa |
| deb4715c | d6578dbf |

After the send adapter landed at ce2b5d61 (62d1f112), merging the
field encoding proof at 0d2df5b1 directly into that commit still
produced 785f0431. The three tools are identical to those for 62d1f112.

### Whole-buffer codec on the entry revision

RTOS 0b1e1797 (tree 8ed3bb38) changes the codec example, its fixtures
and the conformance guide relative to dc5c1ce9 (tree d5dc5de3).
Verify this three-file diff before reusing the identical transaction
and block executors. Build the new codec from the clean checkout with
`cargo build --release --locked -p rtos_executor --example codec_conformance`.
Check its digest in `check/cells/tools.json` before running R13.

The example now checks the checksum over the entire buffer. Of the 156
boundary cases, the new codec accepts 90. The previous stream adapter
accepts 108. Compare the full observations for each digest. Both
historical receipts and new receipts must use their own reader rules.
When combining with further send proofs, register the resulting tree
separately after reviewing the diff.

### RTOS send series on the tick-tock revision

The revised control archive in 0b518fd3 (f35d31a1) changes the shell
script, formal README and workflow relative to cd19d577. Its three
binaries are identical copies from a0ac36af. For the combined previews
start with 5529ed26, then merge the following commits in order. The
first merge includes d5215f22 from 0b518fd3. The table identifies the
resulting source trees, regardless of eventual merge commit IDs.

| Input | Tree prefix | Build |
|---|---|---|
| 0b518fd3 | 5459531e | rebuild with storage, debt and tick-tock changes |
| b1af7844 | a80d47c8 | rebuild with the adapter |
| 84d0fdba | 0b19a41d | rebuild with the dispatch test paths |
| 967f5001 | 81824d2f | rebuild with production sends |
| 148d15d9 | 27aa7b25 | same native sources as 81824d2f |
| 5f79d012 | 3a04e68b | same native sources as 81824d2f |
| d127bbd3 | b110b5aa | same native sources as 81824d2f |
| 82bae422 | b1ef5031 | same native sources as 81824d2f |
| a953cb5e | 8d0780ec | same native sources as 81824d2f |
| 8db0f1bb | f74ccf47 | rebuild after the SDCUTLAST correction |

For each row check the full tree using `git merge-tree --write-tree`
with the preceding merge as first parent. Check every digest in both
manifests. A different resolution or unrelated change requires another
review. The five fresh release builds used separate target directories,
Rust 1.94.1, Clang 21 and all three locked examples. The five merges
from 148d15d9 through a953cb5e change only formal files and the
formal workflow. Verify this against 81824d2f before copying its
tools under those full tree IDs. Rebuild all three examples for
f74ccf47 and replay the transfer, pool, block, recovery and codec
checks. The standalone 0b518fd3 tools cannot serve as the combined
5459531e build.

The hosted evidence controls require a matching codec entry for each
pair of transaction and block executors. The sole codec-only entry is
the frozen 44ef2486 tree. The controlled run checks the actual binaries.

### RTOS send series after the block gas limit changes

Start with the full tree of 382e8420 including 77fbc207. The executor
and block configuration changed after c516aac4. Use locked release
builds for the new base and the three rows with production changes.
Merge each subsequent input into the preceding result in order.

| Input | Tree prefix | Native tools |
|---|---|---|
| 382e8420 | 79490751 | build at main |
| 84d0fdba | 8c8f3705 | rebuild for dispatch |
| 967f5001 | 7de405a0 | rebuild for production sends |
| 148d15d9 | e8931eb3 | reuse 7de405a0 |
| 5f79d012 | 3202cd5f | reuse 7de405a0 |
| d127bbd3 | ba8e96ac | reuse 7de405a0 |
| 82bae422 | a38d013f | reuse 7de405a0 |
| a953cb5e | a797a54d | reuse 7de405a0 |
| 8db0f1bb | 7ff7af91 | rebuild for SDCUTLAST |
| b5e5af14 | befcfcce | reuse 7ff7af91 |
| 94b79594 | 587a2803 | reuse 7ff7af91 |
| 4ea60e80 | 6d9617ae | reuse 7ff7af91 |
| 47ff0aeb | bade24a5 | reuse 7ff7af91 |
| 42aa7712 | 68d4e889 | reuse 7ff7af91 |
| e6878f2e | 7e883d03 | reuse 7ff7af91 |
| 0a0e5638 | c23a25ea | reuse 7ff7af91 |

The final three rows add the paired-send, field reader and reference
window proofs to bade24a5. For direct previews on 382e8420, merge each
revision separately. The resulting tree for 42aa7712 is 2f71844d,
for e6878f2e it is 13365447 and for 0a0e5638 it is cce94b33. The last
tree also results from merging 0a0e5638 directly into b51632cc after
dispatch landed. All three direct previews exclude the SDCUTLAST
change and reuse 7de405a0.

There is also an independent StateInit preview. Merge 362babe1
directly into 382e8420 to get 1106d8bf. Rebuild all three tools for
that tree. It is outside the cumulative sequence above.

The registry pins the executable used for each tree. In a separate
StateInit replay of 179 distinct inputs, 382e8420 differed from C++
on one bounceable message to an absent account with no code in its
StateInit. The transaction and shard account hashes differed. The
independent 1106d8bf preview matched all 179 inputs. The actual
merge is checked below.

After dispatch landed at b51632cc, rebuild all three tools for each
of these trees. Start from b51632cc for each row. The combined tree
must also be identical when merged in the reverse order.

| RTOS revisions to merge | Full-tree prefix | Distinct StateInit differences vs C++ 5d810616 |
|---|---|---:|
| 8db0f1bb | c7346e54 | 1 |
| 362babe1 | 8314bf20 | 0 |
| 362babe1 then 8db0f1bb | 9e7e2913 | 0 |

The StateInit fix landed at a2f3cb0c, tree 8314bf20. All three
independently rebuilt executables matched their registered hashes.
The main replay included 179 distinct inputs and 36 repeats. It
confirmed the single difference at b51632cc and none at a2f3cb0c.
The 26 non-imports were checked separately from the 189 accepted
transaction, account and shard account hash triples.

Start both columns below at a2f3cb0c. In the right column merge
8db0f1bb first to get 9e7e2913. Then merge each row into the previous
result in its own column. Build both trees on the first row from
scratch. Later rows change only proof sources and their workflow,
so reuse the first row's tools in the same column. Cross-check each
tree against the direct merge of that row into the column's starting
point. The SDCUTLAST fix subsequently landed at 25ed9172, tree
9e7e2913. The right column matches all thirteen direct merges into
that main revision. The left column records the pre-fix previews.

| RTOS revision | Without 8db0f1bb | With 8db0f1bb |
|---|---|---|
| 967f5001 | 48b90ad5 | 606c129d |
| 148d15d9 | 698a4b9e | fe1dab62 |
| 5f79d012 | 07f32c32 | 4b0d63c8 |
| d127bbd3 | a672716c | 3c5519fd |
| 82bae422 | 11e5ff73 | 92f8dd2b |
| a953cb5e | 51001fc5 | 00502332 |
| b5e5af14 | a337b708 | 22711df4 |
| 94b79594 | 903d6212 | 95a557d1 |
| 4ea60e80 | 99464531 | 120bbbe3 |
| 47ff0aeb | 6998588b | 3f6ce8c6 |
| 42aa7712 | fe7d7a09 | 8f944ece |
| e6878f2e | 2172c0fd | 4789e035 |
| 0a0e5638 | 03a3ffde | 9fc7291b |

The next send proof, 1abfda8d, checks copying a bit window into a
builder with an append contract. Merge it directly into 25ed9172
or after 9fc7291b in the right column. Both give 90334f2e. Only
proofs and their workflow differ from 606c129d, whose three tools
are reused. The left column ended before this proof.

The append proof at ea5c07f2 checks the unaligned loop used in
the preceding copy proof. Merge it into 25ed9172 directly or after
1abfda8d. Both paths produce bd891189. Only proofs and their
workflow differ from 606c129d. Reuse its three tools.

For reuse, compare the **full** tree to the indicated build. Only
formal/ and .github/workflows/formal.yml may differ. Require the
full IDs in both registries and recheck the three artifact hashes.
Replay transfer, pool, block, recovery and codec for each tree. Compare
192 SEND receipts with C++ for each fresh dispatch-enabled build.
The rows include previews and do not imply the inputs have merged.

### RTOS send series after the depth and broadcast changes

Use the full tree of c516aac4 as the first row. This main revision
includes the Merkle depth, startup recovery, custody test and broadcast
changes after f1d3fafa. For each following row merge the input into the
previous result. Check the full tree ID in both manifests before using
any local binaries. A different merge order can change the tree ID.

| Input | Tree prefix | Native tools |
|---|---|---|
| c516aac4 | b3c52c65 | build at main |
| 84d0fdba | 94088786 | rebuild for dispatch |
| 967f5001 | 41c0954f | rebuild for production sends |
| 148d15d9 | ba8fee90 | reuse 41c0954f |
| 5f79d012 | 87d4b83e | reuse 41c0954f |
| d127bbd3 | 49eca457 | reuse 41c0954f |
| 82bae422 | 3d7e34ec | reuse 41c0954f |
| a953cb5e | 8b18d6ab | reuse 41c0954f |
| 8db0f1bb | adce8056 | rebuild for SDCUTLAST |
| b5e5af14 | 249d5413 | reuse adce8056 |
| 94b79594 | cee5922e | reuse adce8056 |
| 4ea60e80 | 53581324 | reuse adce8056 |

Build the three locked release examples in separate target directories
for each fresh build. For each reuse row, compare the entire tree
against the named build. Only files under formal/ and the formal
workflow may differ. Verify all three digests again after copying.
Replay transfers, pool, block, recovery and codec for every row.
Compare the 192 SEND receipts with the C++ receipts at each fresh
dispatch, production send and SDCUTLAST build. The table records
approved combinations, including previews of changes awaiting merge.

### Combined RTOS previews from c696d0a3

Start at c696d0a3 and merge each input into the preceding result in
table order. Compare `git merge-tree --write-tree` with the full tree
ID in both manifests. The short IDs below identify the rows. Only the
actual fetched main tree can select a preview in a main run.

| Input | Tree prefix | Build |
|---|---|---|
| 4245c036 | c871f338 | rebuild after the Merkle depth change |
| d18f9d78 | 123da1b0 | rebuild after recovery changes |
| f3872f75 | f48f5d20 | rebuild with new account handling |
| ce9f4354 | 14dfec00 | rebuild with the revised listed account rules |

Use a clean checkout for each row, a separate Cargo target directory,
Rust 1.94.1 and Clang 21. Build `txn_execute`, `block_conformance` and
`codec_conformance` together as locked release examples of `rtos_executor`.
Check all three digests. Repeat the native replay and codec checks for
any new tree. The recovery cases exercise block replay and journal cuts.
They do not establish validator session recovery correctness.

## Integrated C++ sends

Twenty-four TOS trees require a second C++ execution. Select the build by
the exact Git tree in `check/compare.py` and use a reviewed RTOS executor
tree from `check/executor-builds.json`. Each row below shares native code
within the row. The other changes in the row affect proofs and their
workflow. All twenty-four trees share transfer definitions, case files and
generated rules.

| TOS source | Build directory under `$LEANTOS_MAIN_TOOLS` | Other eligible trees (abbreviated) |
|---|---|---|
| Integrated send at cea0b0ad | `4f3de5f22944951002d7ed47c5b0878ff4d79bc9` | publication 9f9ce031, entry 0871288c, trial 0197d2db |
| Publication at 21637339 with the gas readers from abae576e | `a1e2acdb4474326448e66e673a0425509f8066aa` | entry 8a527622, trial d764eeef, storage 34f79ab6, completion f0d8dd55, layout 3611ceb8, builder 22dd8f3e, bit writer 9ee780fe, bit copy 025c8ad4, slice view c8f6d47e, data cell e4ce74cd |
| Repeated-root width at 909755c0 | `5e7e48f7605c25daed88719b37adb541d24f5ee9` | storage 3e0bf77a, completion 2e25e3df, layout 9ca381cc, builder ab50c29b, bit writer 1a9ef15c, bit copy c90c5c1c, slice view 83e603f1, data cell ab327cbf |

To reproduce the second source tree before the changes land, check
`git merge-tree --write-tree 21637339 abae576e` against the build directory
name. The other two previews use d36fe1e0 and dc02af31 respectively as
the first parent with the same gas changes. Check the resulting tree
before building. A preview does not certify a later merge.

For storage through the data cell, merge b641c571, b19cffc0, bb6d6fd3,
a16979a2, 048c01cb, c09e3be5, a15a5cc0 and c8345061 individually into
5c96280f or 909755c0. Check the full trees
against `SEND_GAS` or `SEND_WIDTH` respectively. The repeated-root
change affects the native serializer. Build a fresh CLI and both shared
libraries for it. A receipt from another row must fail even when the
same transfer examples produce matching bytes.

Build each source separately with Clang in a clean directory.

```sh
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ -DEMULATOR_STATIC=OFF
cmake --build build --target emulator conformance-ref-cli
```

Retain these three artifacts from the build directory together.

* `test/conformance/conformance-ref-cli`
* `test/conformance/libconformance-ref.so`
* `emulator/libemulator.so`

Copy the files by basename. The Linux runner verifies all three SHA-256
digests in `check/native_scope.py`, then sets LD_LIBRARY_PATH for the
second execution and checks both library resolutions with ldd. Build
paths and Git metadata can affect these files. Review changed digests
and their provenance before accepting another build.

Keep the frozen binaries and corpus for the first run. The second
execution covers transfers, pool admission and payments, blocks and
offline recovery. Each of the three stages (transfer, pool-block and
recovery) emits one receipt with the TOS commit and all three digests.
The evidence checker rejects missing, duplicate and foreign C++ receipts.
It compares
all 158 C++ transfer rows to the frozen execution. Only a nonnegative
finite elapsed_time value in an emulator response may differ. Inputs,
transactions, accounts, actions, error results, VM logs and the presence
of timing fields must agree. Recovery
finishes both frozen clients before switching the C++ library path.
The recovery gate checks eleven ordered database snapshots and one
[transaction and queue transcript](RECOVERY.md#transaction-and-queue-composition)
for each selected executor, including its binary digest. A separate
[state-update transcript](RECOVERY.md#state-update-bytes-and-roots)
binds each block executable to its approved codec and all 1,830
ordered codec results. The
[transaction transcript](RECOVERY.md#account-continuity-and-message-order)
adds 860 typed transaction and message cell observations per codec.
The [immediate import check](RECOVERY.md#immediate-imports)
binds 112 local reimports to their transactions and checks 366 empty
successor queues, 1,434 cells per codec and 1,822 edits.
The [balance transcript](RECOVERY.md#block-value-and-validator-fees)
adds 1,109 flow, state and fee return cell observations per codec.
The [refund transcript](RECOVERY.md#failed-transfers-and-terminal-refunds)
adds 30 typed cells, 12 account proof wrappers and 18 price cells per codec.
The [account path transcript](RECOVERY.md#account-paths-and-balances)
adds 994 old and new account observations per codec.
The [settlement transcript](RECOVERY.md#settlement-of-closed-blocks)
adds 732 account dictionary root observations per codec.
The [paired dictionary traversal](RECOVERY.md#unaffected-account-lookups)
adds 2,658 subtree observations per codec.
The [state table](RECOVERY.md#state-roots-from-child-observations)
checks 23,228 ordinary records, 1,098 state slots and an additional
2,698 pruned branch observations per codec.
[State reconstruction](RECOVERY.md#rebuilding-the-post-state-tree)
checks 319 consecutive trees, 1,098 rejected edits and 366 rebuilt
state proofs per codec.
The [tree history](RECOVERY.md#restarting-the-reconstructed-tree)
requires 506 ordered observations per executor, including ten model
restores and 319 predecessor checks with changed payloads.
The [persistent tree checks](RECOVERY.md#state-proof-readback)
require the exact 366 proof frames, 319 successful and 319 rejected
native continuations, three interrupted retries using database inputs
and three damaged predecessor guards per executor. Eight frozen Rust
fixtures separately exercise stored state identity and cleanup floors.
The [proof frame audit](RECOVERY.md#stored-proof-serialization) requires
366 frame comparisons across 245,516 cell records and 1,470 rejected
edits. The first readback runs Lean. Every other executor must match
the same frame bytes, graph inputs and ordered results exactly.
The [settlement and restart replay](RECOVERY.md#settlements-across-restarts)
binds the same 366 blocks, 576 transactions and 112 reimports to the
ten restores, 26 refusal checkpoints and 2,117 rejected edits per
executor. Its input and output digests supplement the 506-row history.
The [delivery proof replay](RECOVERY.md#neighbor-receipts-and-transit-fees)
checks seven delayed queue removals and two relay paths. It requires
152 negative and 28 positive controls and 41 cells per selected codec.
The [refusal checker](RECOVERY.md#refusal-order-from-projected-fields)
requires 26 rejected contexts, four accepted controls, 240 extra cases
and 164 cell results for each paired codec.
The [repair lease checks](RECOVERY.md#persistent-repair-leases) require
ten named frozen Rust tests, 78,650 paired traces, one cold retry and
36 projected Rattle transitions.
The [cleanup check](RECOVERY.md#cleanup-of-a-retired-namespace) adds
seven Rust manager fixtures, 33,614 paired traces, six cuts, one retry
and 138 Rattle counter transitions.
The [partial directory check](RECOVERY.md#recovery-after-partial-directory-removal)
compares 15 frozen observations with Lean and rejects seven edits in
both the hosted Lean audit and round 14.
The applied-bit proof adds seventeen results on handle serialization,
visible writes and serial scans. The [state readiness check](RECOVERY.md#saved-state-and-formal-application)
adds thirteen named results. Nine [retention results](RECOVERY.md#retaining-required-state)
and seven [checkpoint results](RECOVERY.md#checkpoint-limits-and-required-reads)
bring the audit to 149 Recovery reports.
The [rescan proof](RECOVERY.md#rescanning-committed-shard-references) adds
eleven results and six compile-time checks of replay and refusal in both gates.
The [outbound queue checks](RECOVERY.md#outbound-queue-admission-and-dispatch)
require C++17, 64-bit Rust, 38,528 decision rows, 11 native edits,
eight Rust fixtures, 28,086 scans and 20 Rattle cursor checks.
The [nonempty queue gate](RECOVERY.md#nonempty-outbound-queues) requires
15 accepted and 267 rejected native candidates per frozen validator,
one requeue fixture, 48 cells per codec, 376 rejected edits, 347
projected cursor checks and 33 ordered snapshots per storage adapter.
Round 14 reuses CODEC_TOOLS and the frozen
FEE_TOS Python environment prepared by round 7.
VM instruction and codec tests retain their own pins. This replay does
not establish equivalence for arbitrary transactions or live storage.

## Production executor changes after 44ef2486

The RTOS external message limit change touches account and transaction
execution. A proof-only exception is insufficient. Keep all frozen checks
and rerun transfers, pool admission, overlapping payments, restarts and
block replay with the reviewed main executors. The runner checks both
main refs before and after the suite. It rejects unlisted trees, binary
drift and missing second-run receipts. Native replay at a newer tree
requires LEANTOS_MAIN_TOOLS with a directory named by its full Git tree.
The approved hashes are in check/executor-builds.json. Build each tree
in a clean checkout with

```sh
cargo build --release --locked -p rtos_executor --example txn_execute --example block_conformance
```

Retain the resulting two binaries under that tree. Candidates prepared
from 3aa2e689, 9975a6c2, 4e02f75f and 37b7eb5a are only selected when
their exact tree is on the fetched main branch. The latter adds a
settlement proof module. Include its dependencies when compiling the
Kani quorum harness. No settlement harness result is inferred from it.
The standalone fee, quorum and signing logic is unchanged by these
account and executor revisions. Native tests of the journal exercise
the pinned storage interfaces, without executing transactions.

## CP0 public fixtures and known differences on main

The R12 native run with `--main` preserves the original 8db0f1bb VM
and requires a second pair on the [75 restricted intervals](TVM.md#public-fixtures-and-historical-differences).
The C++ loader checks the selected executable and both libraries.
The second Rust VM was built from ce2b5d61 with
`cargo build --release --locked -p rtos_vm --example conformance`.
Retain `target/release/examples/conformance` under
`$LEANTOS_MAIN_TOOLS/62d1f112d2238f95b84e258e5fd40767204e8db7/`.
The checker pins its digest and requires the selected source tree to
match that build outside `formal/` and `.github/workflows/formal.yml`.
It also accepts the exact [whole-buffer codec tree](#whole-buffer-codec-on-the-entry-revision)
8ed3bb38 after review of the three files above. The VM digest remains
mandatory. No other tree inherits an exception for those file paths.
A production change requires a new reviewed build. The original pair
can still run without `--main`. Only the main replay provides the extra
receipts required by the full suite.

The checker keeps a temporary file of the original requests and results
until the second run finishes. Batches contain at most 1,024 rows.
The 75 transcript digests in `check/vm/profiles.tsv` commit to ordered
JSON arrays of the request without its version, the two original results
and the two main results. Each line uses sorted keys, compact separators
and a trailing newline. The profile comparison independently checks both
protocol versions and the exact set of restored rows.

## Candidate updates

The [candidate update audit](check/updates/README.md) checks 13 Lean declarations separately. It rebuilds 73 summaries from the RTOS revision used by the quorum check and compares 417 predicted event rows with a recorded digest. It includes nine replay controls, five reversed parent pairs and eleven frame edits. It does not run a validator or regenerate the original native receipts.

The native round 13 gate also requires the standalone `kani` command
alongside `cargo-kani`. The [history counter check](CELLS.md#native-history-counter-check)
uses two harnesses on a source extract and rejects a strict limit
comparison before checking the restored code. It runs in the full
native suite with `CODEC_TOOLS`. The hosted Lean count is unchanged.

The [neighbour queue audit](RECOVERY.md#finite-neighbour-queues) adds
37 reports and twelve executable guards in a separate recovery module.

[QueueFrontier](RECOVERY.md#inserting-children-into-the-pending-stack)
imports the audited NeighborQueue module. It adds 14 theorem reports
and eight guards for stack updates and trace certificates.

[QueueLabels](RECOVERY.md#queue-labels-and-key-width) imports QueueFrontier.
It adds 21 reports and eight guards for label parsing and cursor updates.

[QueueSelection](RECOVERY.md#selecting-neighbour-roots) imports QueueLabels.
Its 18 reports and eight guards check prefix projection and composition
with the traversal and import proofs.

The [digest and seed models](TVM.md#digest-and-seed-programs) add
85 theorem reports and eight executable guards. The Lean check builds
SeedContext and DigestInput as importable dependencies before checking
the four modules. Their external word results are parameters.

[QueueHistory](RECOVERY.md#counting-imports-across-blocks) imports
NeighborQueue and adds 11 reports and ten guards for processing histories.

The three [fixed-width slice models](TVM.md#fixed-width-slice-calls)
add 58 theorem reports and nine executable guards. They check the order
of operand validation and gas charges with opaque external results.

The [word models](TVM.md#integer-literals-and-quiet-calls) add 16 and
18 declaration reports to this inventory. Compilation also checks seven
executable guards. The hosted Lean gate needs no native VM fixtures.

The [registered and optional call models](TVM.md#registered-and-optional-calls)
contribute 15 and 19 reports and run twelve guards at compile time.
The F912 guards check both modeled exit codes. The corresponding
equivalence boundary leaves the protocol decision open.

The [extension operand model](TVM.md#extension-operands-and-charge-events)
adds 21 declaration reports and nine inline guards. Its external results
and charge events are supplied inputs. Native fixture replay is separate.

The [ordered forest modules](CELLS.md#ordered-forests-and-repeated-writes)
add 64 declaration reports and twelve inline guards. The gate emits
objects for EntryTrace and the first five of the six additional modules.

### Numeric driver audits

The main Lean inventory includes 31 Ballot reports for finality replay.
The separate extension audit includes 25 RelayWire reports for relay replay.
Both check numeric inputs and result rows. See [finality](FINALITY.md)
and the [extension checks](check/extensions/README.md) for scope.
