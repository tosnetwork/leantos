# Round 14 · Ordered block replay after interruption

The input is an immutable sequence of 366 REL02 block contexts. Split it
at changes of state root using the pinned [round 7](BLOCKS.md) projection.
There are 47 segments. The first entry of each segment installs its own
previous state. Adjacent entries in a segment must link. Re-execution
uses the supplied previous state BOC, not a state database reconstructed
from just the previous receipt.

## What is proved

[Recovery.lean](check/recovery/Recovery.lean) advances a cursor only for
the next linked, durable block. At each step it emits the block position
or the chain length as a sentinel. The replay function looks up each
emission in the immutable chain. Induction proves that resuming at
any cursor reconstructs exactly the committed prefix. Concatenating
that prefix and the pending queue gives the original chain.

For any list of transaction IDs or ordered outputs per block, the same
partition holds after flattening. If transaction IDs are unique across
the input, no replayed ID is applied twice or remains in the pending
queue. Fees on both sides sum to the unbroken total. Folding a
deterministic state update over the emitted suffix gives the state at
the resumed cursor. These theorems require atomic publication of each
block. They assume neither eventual delivery nor progress after an
unbounded number of interruptions.

Rattle proves the cursor and emitted position against AnTT, including
the sentinel at the maximum u32 length. The [decision
maps](BRIDGE.md) connect both expressions to Lean. The first four
recovery controls change the stale check, durability, linkage and
emission condition.
All must fail the intended proof.

## What runs

Run check/verify.sh --main in the [controlled environment](CI.md).
BLOCK_LOG must name a fresh output directory for round 7. After that
step, python3 check/round14.py --main reuses the pinned contexts,
transaction projection and uninterrupted C++ receipts. It repeats real
block execution with both frozen clients and the reviewed Rust main.
For the [integrated C++ send trees](CI.md#integrated-c-sends), it also
runs the rebuilt C++ client. The runner finishes the frozen clients
before selecting the shared libraries for the fourth run.
Fresh processes execute batches of the remaining queue. Every committed
native result must match the uninterrupted one including state root and
ordered transaction and account hashes. Fees, input and ordered output
IDs are the round 7 projection keyed by those authenticated results.
They are not new fields returned by the native executors.

The harness persists the pending queue, cursor, root and ordered receipts
and a transaction index in a separate SQLite WAL database per engine.
All 576 transaction hashes in the fixed input must be distinct. A
unique constraint also rejects reinsertion at a new block position.
The writer exits immediately after dequeue, after receipt insertion,
after the first of four transaction rows, before commit, after commit
and after a truncating WAL checkpoint. Cuts
use fee-bearing blocks with outputs in segment 39. Each reopen checks
the exact durable prefix, transaction and account hashes in order,
and the remaining queue. Duplicate deliveries and
gaps leave both unchanged. Checkpoint observations determine the trace
replayed by Lean and LEANTOS, with intermediate positions inferred from
the verified prefix. Five additional database edits must be detected
and rolled back, including missing transaction rows and a changed
account hash. The model also runs 2,330 transition cases covering
all distinct segment lengths, the empty input and the u32 sentinel.

This is process failure in an offline journal around native executors.
SQLite, filesystem behavior and the pinned corpus are trusted. This
does not cover power failure, production node storage, network queues,
fork choice or reorganization.

## Selecting a checked archive after interruption

[Admission.lean](check/recovery/Admission.lean) models an offline
selection policy. The current pointer holds the height and generation
name of a checked database. Start with no pointer or a valid selected
generation. Two cold reads must each match all four expected block IDs
for the last applied block, shard client, persistent state keeper and
archive garbage collector. A missing ID fails this test. The caller
supplies the remaining checks, including validation of the archive and
its state. An importer exit code alone provides no such evidence.

The base rule uses one reference per height. It permits equal heights.
An interrupted replacement leaves the old selection if it stops before
the atomic switch and the new selection if it stops afterward. A failed
check never publishes. Repeating the exact attempt is idempotent. The
pointer and full checked record give the same selection after every
finite sequence of attempts.

The Pinned rule uses a stable catalog indexed by generation. Each
history has one entry per masterchain height, including the newly
covered shard interval. Different branches may independently pass all
four cursor checks. To advance, the new history must strictly extend
the entire current prefix and its length must equal the proposed
height. Thus equal height preserves the exact selection. A branch
already in conflict remains excluded after any number of later
attempts. The catalog and reference IDs must be trusted, and the caller
chooses the initial history. The policy does not decide consensus
between competing extensions of a common prefix.

For the Pinned rule, insertRetries permits any list of attempts drawn
from a processed prefix to be delivered again before the remaining
work. Duplicates and reordering within that list leave the final
pointer unchanged. The entire attempt must recur, including its
observations and interruption point. A later successful switch after
an earlier interruption is a new attempt.

The function added records the new history entries after each switch.
Theorem reconstruction proves that appending these entries to the
starting history yields the selected history in order. Theorem
unchangedSuffix preserves the exact added list on redelivery.
Theorem resumeFold applies any deterministic state transition to that
suffix starting from the already folded prefix. The result equals a
fresh fold over the selected history. This does not show how many
times a native process internally executes a transaction.

Both rules assume a single writer, stable generation names and contents,
and one atomic pointer replacement visible across process restarts.
They establish no power-loss guarantee or eventual successful import.
These are model results. They do not verify a filesystem implementation
or change how either production node selects a database.

Run `lean -DwarningAsError=true check/recovery/Admission.lean`.
The hosted inventory and the round 14 model check 26 general theorems.
Seven small examples exercise both interruption points, a same-height
copy, a longer fork, a failed external check, a partial first read and
a wrong ID in the second read. The examples and native recordings
contribute no entries to that count.

## Native storage

The second replay uses the same production storage interfaces as the
validator builds. C++ opens `td::RocksDb` at TOS `f076bc6d` and calls
`begin_write_batch` and `commit_write_batch`. Rust opens
`storage::db::rocksdb::RocksDb` at RTOS `44ef2486` and calls
`RocksDbTable::write_batch_sync`. Both perform synchronous writes with
the WAL enabled. These are frozen storage implementations even when the
block executor comes from a newer reviewed revision. The C++ `tddb`
and Rust `rtos/storage` sources are unchanged at `5c96280f` and
`ce2b5d61`, respectively.

[Build the adapters](check/recovery/build-store.sh) from the two pinned
archives with the fee environment, Clang, CMake, Ninja and an offline
Cargo cache for the storage crate. Use an absolute path to a new
directory. The command only adds a target to each private source copy.

The [combined build](#native-startup) includes this step and assumes
the earlier model build and round 7 corpus. The controlled
runner checks [both adapter sources and executable hashes](check/recovery_store.py).
Build paths and toolchain versions can change native executable hashes.
Review every new build before replacing an approved digest.
LEANTOS keeps the approved storage binaries from before the rename.
The adapter sources are unchanged. The renamed targets may produce new
hashes even with identical inputs.

The [C++](check/recovery/store.cpp) and [Rust](check/recovery/store.rs)
adapters take batches from a single offline writer. Each batch tests
key values before applying its puts and deletions. A block requires the
current position, previous root and proof within its segment, pending
block ID, current fees and output count, and absence of each transaction
hash and the new proof slot.
Publishing appends outputs numbered in receipt order. A separate batch
claims only the next output with the exact ID and records the claim at
that ordinal. These 112 claims record test receipts. The guards, schema
and outbox belong to the harness. The [immediate imports](#immediate-imports)
below account for the actual block outputs.

Each executor runs once without interruption and again in fresh batches
starting from the observed database cursor. At three nonempty blocks
and three output claims the writer exits before submitting, immediately
after synchronous commit, or after WAL synchronization and memtable
flush. Reopening in another process must reproduce every key and value
of the expected prefix and both queues. The first interruption leaves
the tentative output or block uncommitted. Subsequent commits append
more outputs while older ones remain pending. Delayed block deliveries,
wrong IDs, gaps, old ordinals and empty-queue requests must fail. Both
final stores must match exactly, including 112 claims, all account
and transaction hashes, the 366 proof slots, the state root and
635046055 in total fees.
Seven on-disk changes to progress, root, fees, a transaction, the
acknowledgment cursor, a claimed ID and pending membership must be
detected individually. The test restores the original data.

Lean proves that after any finite interleaving of published outputs
and acknowledgment attempts, the claimed prefix followed by the
remaining FIFO equals the full list of published outputs. A successful
claim requires a matching ordinal, matching head ID and durable commit.
The proof permits repeated message IDs. The [decision map](BRIDGE.md)
links `Recovery.acknowledge` to AnTT `ack`. Rattle checks the cursor
bounds and the implementation of this rule. The runner compares both
models against the observed prefixes and an eight-step edge trace,
including equal IDs at adjacent positions. Two additional proof edits
change the position check and ID equality.

### Per-executor evidence

Each RocksDB reader emits sorted UTF-8 keys and values separated by a
tab and terminated by LF. The [proof reader](check/stored_tree.py)
checks the exact proof slots for the committed prefix and removes them
from the snapshot projection. The [snapshot checker](check/recovery_receipts.py)
hashes all remaining rows in that order after the exact store check.
Each receipt identifies the frozen or reviewed executable by label and
SHA-256 and records the stage, row count, block cursor, fees, published
and claimed counts, and dump digest. The eleven expected snapshots
come from the immutable corpus and projection.

| Stage | Blocks | Published outputs | Claimed outputs |
| --- | ---: | ---: | ---: |
| Continuous | 366 | 112 | 112 |
| Initial | 0 | 0 | 0 |
| Before commit, block then claim | 226 | 64 | 0 then 14 |
| After commit, block then claim | 270 | 80 | 14 then 41 |
| After flush, block then claim | 337 | 93 | 41 then 69 |
| Finish, block then claim | 366 | 112 | 69 then 112 |
| After rejected redelivery | 366 | 112 | 112 |

The full evidence audit resolves the expected executors from the
recorded revisions. It requires exactly eleven ordered receipts per
executor, so the two frozen engines alone cannot satisfy a review
requiring newer builds. When both reviewed engines are selected this
gives 44 receipts. Each final store has 1,059 snapshot rows and 366
proof rows. Both groups must equal the corresponding continuous rows
even after the last stale acknowledgment.
These digests represent the harness's logical key-value state. They
exclude physical database files and their layout.

### Interleaved publication and claims

The combined Lean model `Recovery.Joint` starts with no published
blocks and an empty outbox. A block attempt appends the outputs of
exactly the block position emitted by the durable cursor. A claim
leaves block progress untouched. After any finite interleaving,
including interrupted writes and arbitrarily delayed retries, the
following lists concatenate in order to the original output stream.

1. Outputs claimed at their original positions.
2. Published outputs still pending in the FIFO.
3. Outputs of blocks beyond the durable cursor.

The proof establishes that replaying an already completed block or
claim position leaves both cursors and both output lists unchanged.
This holds even when two positions have the same message ID. Given
unique IDs the claimed set is also disjoint from both suffixes.
Completing the blocks and draining the queue recovers the original
stream. Projecting the same trace onto block events preserves the
state fold, fee partition and transaction uniqueness result above.

[Archive queue recovery](check/recovery/ArchiveQueue.lean) adds the master
checkpoint that authorizes shard progress. At any point in a valid trace
we may insert a batch of master attempts, shard attempts and claims whose
positions are strictly behind their respective cursors at that point.
The final checkpoint and applied block sequence stay identical. The proof
also preserves the state fold and fee sum, and assumes unique transaction
IDs across the input chain for its no-duplicate conclusion. Output IDs
may repeat. A failed attempt ahead of the shard cursor can become eligible
after a master advance. The `nonStale` example shows why repeating an
arbitrary failed batch would invalidate the result. This theorem concerns
the abstract journal and assumes the stated durable outcomes.

[Archive catch-up](check/recovery/Catchup.lean) proves a bound for
retries that include future positions. After any finite interruption
history, let R be the number of remaining master advances plus remaining
shard advances plus unclaimed output positions across the entire fixed
chain. Each round must include a durable linked attempt at the master
cursor as it stood at the start of the round. Once the master cursor
reaches the end, the same condition applies to the shard cursor instead.
When both have reached the end, the round must include a durable claim
for the first outstanding position and its message, if any. The other
attempts can arrive in any order and may include failures and duplicates.

Within R such rounds, both cursors reach the end and the queue drains.
Two schedules from the same checkpoint then agree on applied blocks
and ordered claims. The state fold and total fees match uninterrupted
execution. The proof assumes valid atomic checkpoints and the stated
delivery conditions. It does not prove that either node supplies those
attempts. In the `noAck` example, both cursors reach the end but a
message remains pending through five rounds without its acknowledgment.

Each interrupted RocksDB replay produces a trace of 370 block
attempts and 126 claim attempts. The attempts include a block and
an acknowledgment interrupted before commit, three duplicate blocks,
and thirteen rejected claims. The driver checks the two Rattle
projections for durable block positions and acknowledgment counts.
It compares all 496 combined Lean states to the expected block
cursor, published and claimed counts, cumulative fees, next pending
ID and last claimed ID. An empty slot uses zero in this projection.
Store snapshots establish batch boundaries. Intermediate positions
are inferred from the ordered requests, replies and reopened contents.

This checks process failure at production database API boundaries in
an isolated harness. It assumes a single writer, the immutable fixture
projections, and atomic synchronous batches. This part of the replay
excludes node startup, multi-database commit, network delivery,
external side effects and power loss.

## Transaction and queue composition

The [Successor module](check/recovery/Successor.lean) combines
[block execution](BLOCKS.md) with the publication and acknowledgment
rules of the test outbox above. The immutable plan contains the candidate at each position
and 47 explicitly supplied fixture segment starts. Within a segment the
previous root must match the durable head. At a segment start the driver
uses an independent fixture pre-state. The accumulated fees, transaction
IDs and outbox span the entire fixture sequence.

For every finite interleaving the ledger equals the fold over the
durable prefix. A changed block position installs the projected root,
adds exactly the transaction fees, appends the transaction IDs in order
and places all new outputs after the older pending ones. Invalid
dependencies, rejected boundaries, mismatched candidates, wrong links,
stale positions and interrupted writes preserve state. An invalid or
interrupted acknowledgment preserves both ledger and queue. Under
distinct transaction IDs no posted ID appears again in the suffix.
Given the immutable plan and the two durable cursors, reconstruction
at any reachable checkpoint gives the same state as uninterrupted
execution, including after any subsequent trace.

[The replay](check/successor.py) projects all 496 attempts into this
model. It checks nine interrupted-store reads against the resulting
roots, fees, ordered transaction IDs and complete claimed and pending
lists. After block 226, with 14 of 64 messages claimed, each native
executor also runs 26 rejected block fixtures. The harness verifies all
reasons, issues no writes for a rejection and checks another database
reopen. Three modeled transaction dependency failures, one broken link
and one changed post-state test the guards separately. With ten restores
the transcript has 537 observations per executor. The evidence checker
pins the transcript and binary digest alongside the existing eleven
ordered snapshots per executor.

This is partial M3 evidence. The block and queue Rattle contracts still
check separate projections. The composition proof is in Lean. Native
executors receive the fixtures independently of the database and the
harness decides which batches to submit. The model assumes authenticated
block projections, supplied state roots and single-writer atomic batches.
It does not derive roots from serialized state or prove the production
validator path, the M2 prerequisites or remote delivery.

## State update bytes and roots

The [root update decoder](check/recovery/Successor.lean) uses the
round 13 big-endian reader to interpret the 69 bytes of a type-4
update. Byte 0 is the tag. Bytes 1–32 and 33–64 encode the old and
new level-zero hashes. Bytes 65–66 and 67–68 encode the respective
depths. Lean proves that encoding and decoding are inverse on fields
that fit and on successfully read byte strings. It also proves that a
changed publication installs exactly the new root from the checked
children. The prior state must agree with the old child at level zero,
including its depth. A bad witness leaves the entire state unchanged.

The [fixture reader](check/block/root_inputs.py) uses the same pinned
Python package as round 7. It reads the third reference of each of the
366 original block cells, observes both children and separately decodes
the supplied predecessor. The [replay](check/root_update.py) checks the
block identity, both state labels, native post-state and all 319 hash
and depth links inside the 47 segments. A second Lean replay uses full
256-bit root values in the publication path. It compares fees,
transaction count, published output count and root after every block.
Six changes per record test truncation, trailing data, the tag, the
predecessor depth and two child fields.

Each selected executor is paired with its reviewed codec. In mode 31
all 366 blocks must reproduce their original serialization digest.
The 366 raw predecessor cells have level one. The generic codec
requires level-zero roots and must refuse these inputs, even though
the block executor uses them as authenticated state projections.
For positive codec tests each predecessor and both update children
are separately placed under a Merkle proof cell. The native reader
must accept all 1,098 wrappers and match every independently computed
wrapper root. The wrappers start in a different serialization format.
The audit checks their mode-31 serialization digests as part of a
pinned, ordered transcript shared by both clients.

The model treats child hash and depth observations as inputs. It
does not reconstruct missing pruned subtrees, prove the hash
implementation, or derive a complete serialized post-state for every
transaction. Each final segment boundary lacks a subsequent in-segment
predecessor check. These distinctions still limit M3.

## Account continuity and message order

[The account replay](check/causal.py) carries each account's most
recent transaction across blocks in the same fixture segment. Lean
proves that whenever the entire sequence succeeds, each observed
predecessor matches the account's prior state hash, transaction hash
and logical time, and the current logical time strictly increases.
On success the result equals the block transaction fold over that
segment. The first observation of each account in each segment has
no earlier record in this model. The replay checks 79 predecessors
within a block and 356 across blocks. Changing any of the 435 prior
logical times must cause a refusal.

The [input reader](check/block/causal_inputs.py) retains the original
message cells and reads the input tag from the first one or two bits.
Of 576 transactions, 404 have no input, 49 have an external input
and 123 have an internal input. Eleven internal inputs have no
matching sender in this corpus. All 112 outputs match distinct
internal inputs in the same block, including six bounced messages.

For a matched ID, the sender account must agree with the message
source, the receiving account must agree with the destination, and
the creation time must lie strictly between their transaction logical
times. Account identity here is the projected 256-bit account field
within the fixture segment. The model does not establish routing
between workchains. The driver rejects a changed source or a creation
time equal to the receiver time for each matched input.

The causal path proof excludes cycles and preserves paths under a
permutation of the transaction list. In the fixture traversal 57
matched messages list the sender first and 55 list the receiver
first. The driver checks delivery on both the original and reversed
lists. This permutation check applies only to message matching.
Account processing and durable FIFO publication retain the original
order.

Each selected native codec checks the types and root identities of
576 transaction cells and 284 message occurrences, comprising 172
inputs and 112 outputs. Both decoder verdict fields and the ordered
serialization digests must match the pinned transcript. The proof
uses fields projected from these authenticated cells. It does not
establish general inter-block delivery or remote acknowledgment.
The fee-return check below identifies the eleven remaining inputs.

## Immediate imports

The [descriptor reader](check/block/immediate_inputs.py) walks the
inbound and outbound message dictionaries. All 112 exports carry
`msg_export_imm$010` and refer to the matching `msg_import_imm$011`
by its cell hash. The two descriptors reference the same envelope.
Its message hash is the dictionary key. Each export is paired with its
sender and receiver transaction hashes and its creation time. Both
routing fields select all 96 destination bits and no envelope has a
custom emission time.

[Lean](check/recovery/Successor.lean) checks coverage in transaction
output order and proves a unique local receiver for each entry. The
forwarding fee in the message equals the remaining envelope fee, the
import fee and the collected leaf fee. Each column totals 305161447.
The 48 depth-zero records begin with their sender's account and
logical time. At depths one and two, 46 and 18 records inherit the
initiator from the sender's local input. The proof follows these
links to a depth-zero sender even with receiver-first enumeration.
Account IDs are the projected 256-bit fields within the segment.

All 366 successor queue records contain empty outbound and dispatch
dictionaries with zero minimums and a present outbound size of zero.
The publication proof separately appends these output IDs to the
test receipt list. No cross-shard enqueue or dequeue is witnessed
by these immediate imports. We make no emptiness claim for the
predecessor queues.

The [runner](check/immediate.py) requires 1,434 cell results per codec.
These cover three roots per block and the reconstructed export value,
envelope and reimport per delivery. Native codecs check cell identity
and serialization. Descriptor fields come from the Python reader.
The executable Lean check rejects 366 changed queue sizes plus eleven
field edits, omission and duplication per delivery.

## Nonempty outbound queues

The [queue driver](check/queue_delta.py) uses its own set of native
candidates. The five accepted families in `44ef2486` include 15
candidates covering cross-workchain transit, two round trips, and
short and long dequeues. Two additional families supply 267 refusals.
The frozen C++ and Rust `validate` entry points receive each full
context and the served states offline. They must agree with every
pinned verdict, including `ok_from_utime_ms` on acceptance and
the exact reason on refusal. These fixtures retain their original
settings, including `skip_shard_signatures` on three accepted and 72
rejected inputs. They do not establish signature verification.

The [reader](check/block/queue_inputs.py) binds the supplied previous
state and the post-state to the level-zero hashes in each update. It
reads the queue minimum, the recorded 48-bit count and all 352-bit
keys. Each key must use the route interpolated from the message
endpoints and the next address, followed by the message hash.
The fixture family uses regular intermediate addresses and empty
dispatch dictionaries. The reader extracts the descriptor fields
needed for queue changes. The separate delivery check below covers
dequeue times and two relay paths. Other descriptor augmentations
remain with the native validators.

A separate capacity fixture supplies three dictionaries from the
C++ collator. It has two entries before and after a transit requeue.
One entry retains its entire value. The other preserves the message
and emission time, changes route and envelope and uses the new block
start as its enqueue time. The Rust validator test scans the same
two changes. This fixture has no enclosing state root. Its record
uses the two dictionary roots and the descriptor root as its ID.

| Descriptor | Count | Queue effect |
| --- | ---: | --- |
| New export | 10 | Insert at emission time |
| Transit | 2 | Insert at block start |
| Immediate dequeue | 14 | Remove on local delivery |
| Long dequeue | 2 | Remove by envelope |
| Short dequeue | 5 | Remove by envelope hash and route |
| Transit requeue | 1 | Remove and insert under a different key |

[Lean](check/recovery/Successor.lean) checks the descriptor cover
in both directions. Every accepted change has strictly ordered
keys, unique message IDs per endpoint, a correct minimum, and
an insertion count minus removal count consistent with the size
change. No existing key is overwritten. The unchanged subsequence
is preserved, and the prior queue with the same removed and inserted
records determines one successor. The driver rejects 376 edits
across the 16 pairs. Each selected codec checks 48 ordered queue and
descriptor root cells. The full candidate verdicts use the two
frozen validators. The main codecs only repeat the cell checks.

The 16 independent inputs are indexed by a test cursor. They come
from separate snapshots and need no shared ancestry. The store
begins with each candidate ID, prior root and ordered queue.
Installation exchanges one pending record for its post-state
record and advances the cursor atomically. Lean links that step
to validation, stable publication, reconstruction and duplicate
suppression. Rattle independently checks the 347 cursor and emitted
slot decisions after projection. These include 267 rejected IDs,
16 negative verdicts on otherwise valid IDs, 16 changed IDs,
16 pre-commit exits, 16 durable commits and 16 stale repeats.

The two storage adapters each perform an uninterrupted run and a
second run with 32 process exits. They compare all records after
each exit and after the last duplicate, for 33 ordered observations
per adapter. Half the durable exits follow synchronous commit and
half follow the additional flush. The guards, queue encoding and
ordinal belong to this single-writer test. This establishes recovery
of the projected records with those RocksDB APIs. It leaves live
validator restart and cross-database atomicity outside this result.

### Neighbor receipts and transit fees

The [delivery reader](check/block/queue_delivery.py) selects witnesses
from the served states in those same fifteen accepted contexts. For
five short and two long dequeues it finds the original envelope and
the next shard's processed cursor. The cursor key gives a shard and
masterchain reference. Lean requires the same height in the referenced
state header. That state supplies the current
sender's cutoff, using its own logical time for the masterchain or
the matching workchain and shard descriptor otherwise. The two sparse
shard paths are followed only as far as the required leaf.

The [Delivery results](check/recovery/Successor.lean) check ownership
of the next address and compare the emission time and message ID
lexicographically against the processed cursor. A message from outside
that range must have been enqueued strictly before the sender cutoff.
The descriptor must name the neighbor's end time. Receipt coverage is
ordered, including the empty list. Missing or invalid receipts prevent
the queue installation. A valid set leaves the previous cursor rules
intact, including duplicate suppression.

Two four-block fixture groups expose the original export, relay,
destination transaction and delayed removal of the original queue
entry. The reader matches both transactions to the message, both
envelopes to the import and export records, and the relay price to
configuration 25. Lean checks the two queue insertions and original
deletion, message and time preservation across the changed hop, and
the source, relay, destination and acknowledgment time constraints.
Each example carries 100,000,000 units of principal. The fee of 6,054
splits into 2,017 in transit and 4,037 at delivery. The transit share
uses the observed fraction of 21,845 divided by 65,536 with truncation.

All seven witnesses have equal cursor and message positions, and the
processed range equals the owner shard. The driver adds 28 positive
boundary cases and rejects 112 receipt edits and 40 relay edits. The
four-codec gate checks 41 cells per codec including the original proof
wrappers, envelopes and price records. The reference model assumes
the supplied observations. It does not authenticate the neighbor set,
establish uninterrupted ancestry between the selected blocks, prove
the route generator or cover all cursor layouts.

## Block value and validator fees

[The balance reader](check/block/flow_inputs.py) reads account totals
and validator fee reserves from the third reference of both unsplit
state children in each update. It also reads the nine-field
`ValueFlow`, ordered transaction fees and forwarding fees of internal
inputs. All 366 updates expose both balance records. The replay checks
that each of the 319 adjacent pairs inside a fixture segment agrees
on both totals.

The eleven internal inputs without a transaction sender are
masterchain fee returns. For each one the reader follows
`McBlockExtra.recover_create_msg` to its immediate input descriptor
and envelope. Both message ID and receiving transaction ID must agree
with the unmatched input. Its value must equal the recovered amount.
The check includes the zero source on the masterchain, destination
workchain, flags, forwarding fees, creation time and logical time.
It assumes the approved configuration, recipient selection and routing
already checked by the production boundary.

The [Lean model](check/recovery/Successor.lean) checks the block flow
equation, opening and closing account totals, validator reserve
movement and the decomposition of collected fees. It derives these
relations for successful blocks and sums them over uninterrupted
segments.

* Closing accounts plus exports, transaction fees and incoming
  forwarding fees equal opening accounts plus imports, minted funds
  and fee returns.
* The validator reserve increases by collected fees and decreases
  by fee returns. Collected fees include imported fees, creation
  fees, transaction fees and incoming forwarding fees.
* Combined account and reserve totals, plus exports, equal the
  opening combined total plus imports, imported fees, creation fees
  and minted funds. A fee return moves funds between the two totals.

[Replay](check/value_flow.py) compares the observed fee movement to
actual publication of the projected transactions. Seven altered
fields or opening states per block must be rejected. Each codec
checks root identities and serialization digests of 366 flow cells,
732 balance cells and eleven fee return descriptors. These are generic
cell checks. The field projections come from the pinned fixture
decoder. This evidence covers the native currency in the original
value flow format only. It excludes burns, extra currencies, split
and merge transactions, unobserved state and a general production
equivalence proof.

## Failed transfers and terminal refunds

The six aborted computations among the 576 REL02 transactions each
consume a bounceable internal message. Each failed transaction issues
one refund to the original sender. The receiving transaction consumes
that bounced message, succeeds and emits no further output. Message
hashes, account identities and creation times identify each leg even
when traversal visits the failure first. The receipt's previous
transaction hash and previous account state must both match the sender.

[The projection](check/block/refund_inputs.py) reads the old and new
recipient account cells from the Merkle update by their level-zero
transaction state hashes. Configuration parameters 18, 21 and 25 from
the associated masterchain state supply storage, gas and forwarding
rates. This projection requires workchain zero, a single storage price
period and no outstanding rent. It checks the observed gas usage,
bounce size and storage interval against the observed charges.

[Eleven Lean results](check/recovery/Successor.lean) connect the
accepted cases to the frozen transfer rules. In particular,
`Refund.execute` shows that `Transfer.run` with the supplied failure
observation returns the matching balance, charges and bounced message.
Rent is taken from the old account balance. The original message value
covers the refund, gas and both portions of the forwarding fee. The
retained portion belongs to the failed transaction's total fee.
Counting rent again against the message would overcharge it.

Each paired native codec checks 18 transaction and 12 message cells,
12 Merkle proof wrappers for the pruned accounts and 18 price cells.
The driver rejects twelve changes per case. These checks use the
existing block execution verdicts and configuration snapshots. They
do not derive the VM failure or usage from bytecode, prove the
configuration lookup, or cover insufficient funds, multiple price
periods or inter-block delivery.

## Account paths and balances

For every touched account in each block the [dictionary reader](check/block/account_inputs.py)
follows the address bits from the previous state and the updated state.
A mismatched label or empty dictionary establishes absence. A pruned node
on the selected path fails the check. A present account must match its
address, workchain and leaf balance. The state hash comes from the
account cell at level zero. The last transaction hash and logical time
come from the surrounding `ShardAccount`.

[The replay](check/account_path.py) partitions each block's transactions
by account, preserving their order. The 497 paths include 419 single
transactions, 77 pairs and one triple. Six accounts are absent initially.
All 576 postings consume the preceding state hash, previous transaction
hash and logical time. Each credits the internal input value, debits
the transaction fee and pays outgoing values with their remaining
forwarding fees. The resulting hash, last transaction, time and balance
must exactly match the closing dictionary entry.

The [Lean fold](check/recovery/Successor.lean) proves that each prefix
of any successful finite path remains solvent. A rejected prefix cannot
succeed by extending the path. The projected transactions satisfy the
link conditions of `Block.step` and the fee total from that fold agrees
with the balance equation. The driver rejects 3,976 edits to opening
cursors and the first posting of each path.

For each paired native codec, 994 observations cover both endpoints.
They include six synthesized empty-account cells for the observed lookup
absences and 479 Merkle proof wrappers for accounts with pruned
descendants. The native codecs check cell identities and serialization.
The lookup and field extraction use the pinned Python reader. This is
not a proof of the dictionary parser, unchanged accounts, bytecode
execution or construction of an arbitrary successor state.

## Settlement of closed blocks

All 366 REL02 blocks have zero imports, exports and minting in the
original value-flow record. This closed case permits a comparison
between the account proofs and the block totals.

* [The reader](check/block/settlement_inputs.py) extracts the root
  augmentation of the old and new account dictionaries. Their balances
  must match the two state totals. Each paired codec checks all 732
  proof wrappers.
* [The replay](check/settlement.py) takes the same account groups
  and block records used in the preceding checks. Each input credit
  agrees with the carried value. Each output debit includes the
  remaining forwarding fee. Matching uses complete triples of message
  ID, value and forwarding fee, with no duplicate delivery IDs.
* [The Lean model](check/recovery/Successor.lean) checks every account
  path and a permutation of the block's transaction list. All internal
  deliveries form a permutation of outgoing messages plus at most one
  fee return. This covers 112 local deliveries and 11 masterchain returns.

For any accepted group of paths the touched accounts' closing total
plus transaction and forwarding fees equals their opening total plus
the returned funds. Combining this equality with the block value flow
proves that subtracting the touched balances leaves the same amount on
both sides. Adding the validator reserve instead gives a net increase
of exactly created funds and imported fees.

The driver checks both orders of the account groups and rejects 1,908
edits, including missing and duplicate groups on 222 nonempty blocks.
The other 144 blocks carry no transactions. These results concern the
aggregate of untouched balances. They do not show that each untouched
account is unchanged or that an arbitrary serialized dictionary has
the correct augmentation.

## Unaffected account lookups

The [paired dictionary traversal](check/block/footprint_inputs.py)
follows only branches that contain a touched account. The 366 pairs of
old and new dictionaries yield 491 existing account leaves, six
insertions and 1,329 pairs of matching subtree commitments. The replay
requires every touched address and both of its endpoint records from
the [account paths](#account-paths-and-balances). No key may appear
twice or disappear from the projected change set.

Each insertion splits an existing compressed label. The traversal
checks the common bits, both directions at the new fork and the
retained suffix. Four retained branches contain no changed key. Their
shorter labels change the physical cell, so the check compares the
payload and child commitments after removing each label. The other two
retained branches also contain an updated account. The traversal
continues through those branches. General deletions, repeated splits
at one label and arbitrary edits to compressed dictionaries are
outside this reader.

The [Lean proof](check/recovery/Successor.lean) treats an opaque
subtree as a commitment and a lookup function shared by both states.
For every such function, every address outside the supplied change set
returns the same result before and after the update. A listed address
returns exactly its supplied endpoints. A separate lemma shows why
splitting a compressed edge to insert an initially absent account
preserves all old lookups, in either branch direction.

The [replay](check/footprint.py) checks 2,658 subtree observations per
paired native codec. It rejects changed root hashes and depths, missing
and duplicate addresses and changed closing balances. The preservation
theorem is conditional on the projected dictionary structure and
shared interpretation of opaque subtrees. Equality of two commitments
alone does not prove byte equality or uniqueness of the underlying
contents.

## State roots from child observations

The [state reader](check/block/state_inputs.py) follows the previous
state and both children of the serialized update for all 366 blocks.
It interns cells by kind, bit length, payload and ordered child indices.
A reused structure must yield the same hash and depth. The resulting
child-first table has 23,228 ordinary records and 2,698 mask-one pruned
branches. Each of the 1,098 selected slots must match its corresponding
hash and depth from the [update check](#state-update-bytes-and-roots).

For an ordinary record the [Lean driver](check/recovery/SuccessorOracle.lean)
checks the reference bounds and depth and emits the level-zero byte
sequence using the [cell model](check/cells/Cells.lean). The
[caller](check/state_roots.py) independently assembles the descriptors,
payload, ordered child depths and child hashes, compares every byte and
runs SHA-256 on the emitted sequence. A pruned branch contributes its
stored pair. Its payload must contain exactly the tag, mask, 32-byte
hash and two-byte depth. Each paired native codec checks a proof wrapper
for every distinct pruned branch.

The [fifteen Lean results](check/recovery/Successor.lean) include
uniqueness of the observation table for a fixed digest function and
ordered record list. An ordinary observation uses only earlier entries.
An unmatched slot leaves the state unchanged. When submission changes
the state, the previous and old observations agree and the selected
post-state entry contains the published root. The replay rejects a
changed depth and a changed tag or forward reference for each record,
plus each of the three missing slots per block, for 52,950 edits.

These statements start from the projected records. They assume the
external digest operation and the stored observations for missing
subtrees. They leave the native state decoder, higher levels and the
derivation of the complete new state from transaction execution open.

## Rebuilding the post-state tree

For the updates in this corpus, every pruned reference in the new
tree also occurs as a pruned reference in the old update tree. The
[reconstruction](check/block/rebind_inputs.py) walks that old tree and
the previous state in parallel. Their observations must agree along
each visible path. Ordinary records must agree in payload, bit length
and child order. At a pruned branch the reader records the corresponding
previous subtree. A repeated hash and depth must lead to the same
serialized subtree.

For each new pruned branch, the reader substitutes the previous subtree
selected by the hash and depth. It reconstructs ordinary parents and
checks every resulting observation. Counted once per distinct pair in
each block, 4,868 old entries provide 4,072 substitutions. In 2,940
cases the replacement is an ordinary subtree. The other 1,132 remain
pruned. Each of the 319 consecutive transitions matches the next
previous state in both the Lean tree comparison and the reader's
serialization. The 47 segment ends have no following comparison.

The [Lean proofs](check/recovery/Successor.lean) characterize successful
rebuilding after matching the old tree. It succeeds exactly when the
new pruned observations are contained in the old pruned observations.
For every substituted path, the entire selected subtree occurs at a
corresponding path in the previous state. Every visible ordinary path
retains the same payload, child observations and level-zero computation
for any supplied digest function. An unknown branch prevents submission.
The published root agrees with the rebuilt observation on a changed
submission, and the successor invariant is preserved.

The [driver](check/recovery/SuccessorOracle.lean) checks the same
submission against the earlier state table. It refuses a changed old
payload and invalid old or new anchors for all 366 updates. Each paired
codec checks proof wrappers for all 366 reconstructed trees. The
[receipt check](check/rebind.py) includes each codec and its paired
block executor. This models the observed level-zero updates only.
Production may also resolve a pruned reference from an ordinary old
node. General update acceptance, lazy loading, physical graph sharing
and hidden subtree contents remain outside the proof.

## Restarting the reconstructed tree

The [tree history](check/tree_history.py) replays each engine's
370 block attempts and 126 acknowledgment attempts against the same
immutable state records and updates. It checks the reconstructed hash
and depth, completed block count, fees, ordered transaction IDs,
published and claimed counts and message order after every step. The
predecessor comparison includes payloads and ordered descendants. A
changed payload with the same root observation must fail at all 319
continuations. Segment starts use their own supplied previous trees.

The driver restores the model ten times. Nine restores coincide with
actual database readbacks. The tenth repeats the restore after rejected
inputs at the cut with 50 pending messages. Those refusals have no
accepted tree update. Their original successor checks remain mandatory.
Each restored tree must equal the pre-restart tree and each restored
ledger and outbox must equal the pre-restart state.

For an immutable plan, [24 Lean results](check/recovery/Successor.lean)
cover tree comparison, update submission, queue and ledger effects,
checkpoint recovery and replay. A changed step requires the next
position and a durable write. Replaying that position after any suffix
has no effect. An acknowledgment preserves the tree. Given byte-valued
update payloads, every nonempty reachable prefix has a tree whose root
matches the ledger. For two runs with the same block and claim cursors
the complete images agree. Restoring before any suffix yields the same
image as uninterrupted execution.

## State proof readback

Each [RocksDB adapter](check/recovery_store.py) writes the complete
serialized proof for each of the 366 reconstructed trees in the
same synchronous batch as the new cursor, ledger and outbox effects.
The next write checks both the absence of its own slot and, within
a segment, the exact bytes of the prior slot. At the first block cut,
three separate edits remove the predecessor, shorten it or replace it
with an equal-length proof for another state. The write must skip,
the cold reader must refuse the damaged record and the repaired
store must match all keys.
At the three block restarts the native executor takes its first
previous state from the reopened database.

After reopening the final store, the [reader](check/block/stored_inputs.py)
decodes each persisted proof. On all 319 links it matches the old
update against the preceding decoded state and reconstructs the exact
next proof. The original previous-state field is discarded.
[Native replay](check/stored_tree.py) takes this prior state as its
input and checks every result field. Substituting the post-state
instead must yield a previous-state mismatch on all 319 links.
The 47 segment starts retain their supplied starting states.

The [Lean driver](check/recovery/SuccessorOracle.lean) reconstructs
the 366 readbacks from 15,365 projected records. It checks the proof
texts and structural trees, uses the loaded tree in each linked update
and tests absent, short and changed slots. The 21 StoredTree results
prove the read and restore conditions, refusal without mutation,
agreement with the fixed plan, effects of a successful publication,
duplicate suppression and resumption after a checkpoint. They assume
a faithful external decoder and expected proof text. The serialized
form includes opaque pruned branches.

Eight separate frozen Rust fixtures cover a cold persistent state
file, snapshot identity, floor custody and re-pinning, unpublished
bootstrap recovery, a stale floor, interrupted adoption and garbage
collection order. These fixtures and the isolated synchronous stores
exercise process restarts. Full node startup on these 366 frames,
power failures and arbitrary lazy-store recovery remain open.

## Stored proof serialization

[Frame verification](check/state_frame.py) connects the 366 proof slots
above to the round 13 reader. The decoder supplies each physical cell's
state-table index, level mask and ordered reference positions. Lean
checks the state tree at the wrapper's sole child, forward references,
the exact ordinary children in order, mask propagation, leaf anchors,
payload completion and field bounds. It reconstructs the proof tag,
level-zero hash and depth, every descriptor, payload and reference,
and the full envelope. The result must equal every byte of the proof
read from storage. The first executor supplies the 10,099,523 bytes,
245,516 cell occurrences including wrappers and the graph witness.
Every later executor must reproduce the same bytes and witness.

[The 32 StateFrame results](check/recovery/Successor.lean) prove that
the checked bytes parse to the checked records through
`Cells.Layered.parse`. Two accepted witnesses for the same frame
must agree on widths, root observation and physical records. A changed
frame cannot authorize a submission with the same witness. For a
checked frame, submission reduces to the existing stored-tree step.
The proof covers publication, output order, duplicate suppression,
restoration and resumption under the preceding plan assumptions.

The [driver](check/recovery/SuccessorOracle.lean) exercises the direct
parser on a representative of each observed reference and offset width
pair, (2,2), (2,3) and (1,2). It rejects two byte edits per representative
and four graph edits per frame. The inverse theorem covers every accepted
frame. This scope uses one root, a level-one state in a level-zero proof,
and no index, cache bits, stored hashes or checksum. It checks the
witness supplied for each observed frame. Other cell orders, base64
transport and the digest function remain outside this proof.

## Settlements across restarts

The [joint replay](check/composition.py) feeds one immutable plan to
the [Lean driver](check/recovery/SuccessorOracle.lean). For each of 366
closed blocks it compares the two ordered transaction projections,
replaces only the old and new root labels by the corresponding full
root values and checks the candidate against the state update. The
account postings and delivery descriptors must agree on every message ID
and forwarding fee, including multiplicity. The driver uses the preceding
row's post balances and stored proof for all 319 links. The 47 segment
starts instead use their supplied origins.

The 50 [Composition results](check/recovery/Successor.lean) connect
this acceptance rule with publication and restart. A changing step
requires a successful verdict, a checked settlement and local delivery
report, the exact successor tree and a durable attempt at the current
cursor. It preserves previous claims and appends local receipt IDs in
transaction order. The on-chain outbound queue remains empty. A pair
of consecutive advances with the supplied prior balance and checkpoint
must agree on the intervening state tree and balance. Total accounts
plus validator balances grow only by created value and imported fees.
The fee ledger accounts for forwarding charges separately.

An arbitrary sequence of these attempts and claims projects to a
history on the same plan. A rejected verdict preserves the whole
image. Successful publication cannot be repeated. Reopening an
accepted stored frame after a prefix and processing the suffix gives
the same result as uninterrupted replay. This uses the frame witnesses,
fixed plan, supplied balances, verdicts and durable cursor observations.
The theorem does not derive native execution, validator consensus,
database crash atomicity or nonempty network queue behavior.

Each executor produces 506 existing history observations and 26 extra
refusal observations. Immediately after the second restore the driver
applies each native refusal code to an otherwise eligible next entry
and compares the unchanged tree root, fees, IDs and queue against the
executor checkpoint. This exercises the rejection gate without assuming
a valid settlement for a rejected context. The driver also rejects
1,098 changes to reported fees, queue sizes and roots, 319 missing
prior balances, 222 shortened transaction lists, 112 fee changes that
preserve the local descriptor equations and 366 altered successor trees.

## Refusal order from projected fields

The [negative reader](check/block/refusal_inputs.py) receives the 26
rejected contexts without their reason labels. It locates the four
accepted controls by workchain and sequence number and requires an
identical block header. It reads the level-zero observations on the
old side, the pruned pairs on the new side, the predecessor hash,
masterchain inputs, visibility of the history entry for sequence zero,
account path visibility, transaction times and transaction hashes.

The [Lean model](check/recovery/Successor.lean) and the
[independent replay](check/refusal.py) choose the first failed check.
The order matters when more than one check would fail.

| First failure | Cases |
|---|---:|
| Missing update observations | 8 |
| Mismatched predecessor hash | 4 |
| Missing master context or wrong master state | 2 |
| Configuration needs a pruned history path | 3 |
| Pruned account path | 1 |
| Transaction time or logical time | 4 |
| Transaction differs from the accepted execution | 4 |

The eight failed updates have 72 missing hash and depth pairs in
total. Four reversed updates also fail the predecessor comparison.
Transaction checks follow the accepted block's account and transaction
order. A changed time takes precedence over a changed transaction hash.
The four unmodified controls must pass. Each paired codec checks 164
cells or proof wrappers. The driver checks eight additional cases for
each context and control.

Eighteen Lean results connect update coverage to the earlier rebuilding
proof, characterize the first failed transaction and show that refusal
preserves the entire tree, ledger and queue before any subsequent
actions. The input projection supplies cell visibility and execution
results. In particular the fee edits use the transaction hash from
the accepted control at the same position. This checker does not run
the VM. It covers the seven classes in these fixtures and leaves
other decoding, configuration and execution failures open.

## Native startup

The [startup checks](check/recovery_boot.py) run two different production
fixtures in new private directories. They share neither an input chain
nor a database layout. The paired REL02 comparison above continues to
use both block executors. These startup tests add direct evidence about
the boundaries between databases and the software that reopens them.

Build with the same frozen sources as the storage adapters. The build
also needs LLD and the offline Cargo dependencies for the node and its
library tests. The second build places a copy of the two storage
adapters in the combined tools directory. The runner checks the hashes
of all ten inputs, including the Rust durability block, state and the
offline candidate validator. If you already have the nine original
files, set `RECOVERY_VALIDATE` to the separately built
`validate_conformance` executable. The default location is
`$RECOVERY_TOOLS/validate_conformance`. Both paths require the same
reviewed digest in [the queue runner](check/queue_delta.py).
Build paths and linker choices can affect hashes.

```bash
check/recovery/build-store.sh "$STORE_BUILD"
export RECOVERY_TOOLS="$STORE_BUILD/tools"
check/recovery/build-boot.sh "$BOOT_BUILD"
export RECOVERY_TOOLS="$BOOT_BUILD/tools"
python3 check/round14.py --main
```

The C++ test uses a pinned genesis BOC. Manager and the consensus
journal are reopened from disk. The test checks both the expected
records and their absence under a different root. A separate
uninterrupted run supplies the expected block ID, candidate and
post-state root. Four cuts exercise these persistence boundaries.

| Durable evidence at the cut | Cold read and replay |
| --- | --- |
| FinalCert journal | No target handle or finalized marker, then recovery |
| Journal and signatures | Matching signatures before BlockProof, then recovery |
| Accepted proof and state | Proof and state read back before and after the marker |
| Finalized marker | Exact certificate replay without repeating AcceptBlock |

Each interrupted run must recover the uninterrupted state and the same
candidate. Certificate and proof bytes are checked within a run because
fresh fixtures can have different signature bytes. One more test
reconstructs evidence using only database and archive roots. A separate
test accepts the successor from a restored session, checks both records
in a third process and verifies the advanced Pool anchor. The C++ cuts
are controlled write boundaries with fresh readers, not power failures
or full validator-engine launches.

Two further C++ runs check the cold reader and the startup consumer.
Standalone acceptance must recover the same block ID and state root.
The fixture also requires a wrong proof hash and a missing handle to
produce distinct errors. The consumer reopens the writer's store,
checks that the retained proof carries the journal certificate's three
signatures and verifies it in a fresh store. The fixture's altered
signature case must leave the proof absent in a separate store.

The startup probe checks the same two inputs and a moved frontier.
All three must preserve the genesis tip. A verified proof is present
without receipt or application of the block. Rejection leaves an
unproved handle. The moved frontier must leave the handle absent.
These are observations of the pinned C++ entry points. They add no
assumption about cryptographic security or native write atomicity
to the publication model.

The Rust tests use a separate synthetic genesis. They cover dynamic
cells after a WAL interruption, archive and import consumers, pending
archive records, lease restoration, checkpoint ordering, durability
before reporting state or collecting archives, and the metadata
writer. One test starts the actual executable on loopback with ephemeral
ports and empty peer lists. The [fixture launcher](check/recovery/start-node.sh)
runs the executable once with `--process-conf-and-exit` to generate the
initial config. It disables archive catch-up on the synthetic genesis,
which has no archive peers. Every actual start keeps the fixture's
`--initial-sync-disabled` flag and replaces the launcher process with
the pinned executable. No database edits occur in the launcher. After each
of two successful starts the test kills its own child. The second process
must reopen the same database without an intervening inspection. The
test compares the acknowledged rows, applied handle, head, shard cursor,
zerostate and recovery records. A conflicting shard checkpoint must
prevent startup and preserve the rows and restoration marker.

The formal model describes one C++ candidate whose records have already
been matched. The four evidence bits must form a prefix. Eleven masks
with a gap return refusal code 5. Zero means no journal and four means
already finalized. Only phases 1–3 can advance on a durable repair.
Lean proves the exact phase after an arbitrary finite list of writes
and that a published position cannot advance the ordered cursor again.
Rattle checks both AnTT functions. The bridge checks the common terms
in both kernels. All sixteen masks cross eight sequences of three
write outcomes. Only the endpoints at each C++ cut and recovery are
observed. Intermediate model steps carry no claim about the number
of native writes. Four Rattle edits and nineteen native log edits must
be detected before restoration.

The model assumes an immutable candidate and trusted storage observations.
It does not prove atomicity across databases, startup equivalence on a
shared production chain, network side effects, or behavior under power loss.

## Nonzero history and pending deliveries

[History recovery](check/recovery_history.py) uses the same approved
Rust test and node binaries. No new environment variables are required.
The frozen fixtures import authenticated masterchain and workchain
history through height four. They generate the node configuration in a
separate invocation. The launcher verifies loopback addresses and empty
peer lists and disables archive catch-up before configuration generation.

Four scenarios each start the actual node twice, terminate it after
services start and reopen the same private databases. These runs cover
ordinary history, two legacy zerostate file layouts and retained finality
without validator keys. Recovery must preserve the archive packages,
blocks, proofs, state roots, indexes and four progress cursors. A fifth
scenario presents four invalid inputs during the archive Building phase.
Each must refuse startup and preserve the packages and recovery records.
This checks refusal only. Successful lease release and subsequent
archive truncation are outside this evidence.

The retained finality fixture begins with one pending source for
masterchain block three. After both starts the pending scan must be
empty and the outbox must hold the expected delivery, including its
block and certificate. Twelve separate outbox tests cover reopen,
capacity, stale completion, uncertain writes and failed checkpoints.
Four child exits exercise three delivery stages and a WAL checkpoint.
Three further tests exercise prepared and ready replay, recovery after
only the source survived, and historical evidence across a WAL reopen.
The runner requires exactly one passing named test per case. Five edits
to the history evidence must fail before the original is checked again.

For one immutable delivery identity, Lean models the source and durable
outbox using three phases.

| Phase | Pending source | Durable outbox |
| --- | --- | --- |
| 0 | yes | no |
| 1 | yes | yes |
| 2 | no | yes |

A matching durable stage can advance from zero to one. A matching
acknowledgment can release the source only from phase one. One attempt
can complete both steps. An interruption can leave the delivery in phase
one, where a later attempt may acknowledge the existing record without
creating another. For arbitrary finite attempts from phase zero, Lean
proves that each threshold is crossed at most once and the second
crossing requires the first. Rattle proves the two [mapped
decisions](BRIDGE.md) and a Python model checks both intermediate and
final phases on 1,536 traces of three attempts. Four proof edits must
fail at the affected postcondition.

The formal result counts logical changes per identity. Identity matching,
the interpretation of a durable receipt and the test fixtures remain
trusted. Native reopen results establish the checked endpoints. The tests
do not trace every native write, establish exactly-once network delivery
or assert a shared chain between these Rust scenarios and C++.

## Closing a completed delivery

For one fixed delivery and generation, a completed payload stays in the
outbox until durable confirmation. The [close model](check/recovery/Recovery.lean)
tracks the payload, outstanding offer, release record and cleanup journal
independently. One atomic write changes them at each step.

| Committed step | Payload | Open offer | Release record | Cleanup journal |
| --- | --- | --- | --- | --- |
| Initial | yes | no | no | no |
| Offer | yes | yes | no | no |
| Confirmation | no | no | yes | no |
| Cleanup | no | no | no | yes |

An error can leave either the old or the new snapshot on disk. Both
outcomes disable reads and writes until a successful reopen. Lean proves
that an arbitrary trace preserves the four allowed layouts, that the
payload cannot reappear and that a completed position cannot change
state again after intervening requests. The projection onto the
[existing cursor](BRIDGE.md) accounts for stage order, matching,
writer availability and whether the batch persisted.

The [driver](check/recovery_close.py) compares 2,888 two-action traces
between Lean and Python. It starts from every layout with both writer
states. Each request varies the stage, binding match and three write
outcomes. A separate action reopens the store. Both intermediate and
final observations include the durable stage, visible records or read
refusal, and emitted slot. Rattle checks the 48 distinct effective
cursor inputs, including each prefix needed to reach them.

Twelve isolated Rust tests cover the close protocol. Two use real
RocksDB snapshots. They check retention and refusal to recreate a
closed delivery after reopening, and admission up to 16,384 records
while preserving both pending deliveries on refusal. The capacity
fixture seeds encoded history. It does not run 16,384 native deliveries.
Other cases use a test store or codec to exercise generation allocation,
identity mismatch, replay, uncertain writes and exact removal alongside
the cleanup journal.

The model assumes the native eligibility, binding and custody checks
have supplied a match decision. Cleanup represents a single journal
entry for this identity. The tests do not prove the implementation of
the batch API or exercise real disk exhaustion, live transmission or
the separate storage and recovery of a remote receipt.

## Persistent repair leases

Several repair records can protect the same dependency. Releasing
one generation must leave every other holder intact. The
[Lean ledger](check/recovery/Successor.lean) uses zero-based positions
for the positive generation numbers. A new generation protects before
custody. Either active state permits an exact release. Live records
can disappear, but the highest committed generation never decreases.

The three write outcomes distinguish success, failure with the old
disk contents, and failure with the new disk contents. Both failures
block writes and deletion even if the last release reached disk. A
successful cold validation reopens the surviving image. Lean proves
that a committed deletion cannot be undone by any suffix of operations.
A stale release cannot remove a later holder. When the ledger is open,
its own barrier clears exactly when no live owner remains.

The [driver](check/recovery_lease.py) compares Python and Lean on
all 78,650 two-action traces at a generation limit of two. They span
each possible disk image, both writer states and 55 actions, including
a position beyond the two slots. A six-step trace confirms that after
an uncertain release reaches disk, reopening and allocating a new
generation leaves the old release harmless. Rattle checks the 36
distinct inputs to the generation cursor using the archive driver.
Only this counter projects to the existing cursor proof.

Ten isolated tests of the frozen Rust ledger exercise the binding
codec, generation checks, exact release, shared counts, read contention,
cold recovery and failure paths. Each requires a separate passing result.
These are native assertions, separate from the two-generation traces.
Admission abstracts identity, gates, dependency digests, budget and
capacity checks. An existing binding can return its generation without
a new write. The model describes the state change and leaves response
codes, lock interleavings, database implementation, other garbage
collection barriers and C++ behavior outside its scope.

## Cleanup of a retired namespace

The [cleanup model](check/recovery/Successor.lean) follows one
authenticated namespace with a released close and one matching lease.
The durable position includes directory absence and lease absence,
which cannot be recovered from the journal tag alone.

| Last completed boundary | Cleanup journal | Directory | Close | Lease |
| --- | --- | --- | --- | --- |
| None | Pending | present | present | present |
| B0 | Deleting | present | present | present |
| B1 | Deleting | absent | present | present |
| B1′ | Deleted | absent | present | present |
| B2 | Releasing | absent | absent | present |
| B3 | Releasing | absent | absent | absent |

A worker can retry removal until absence is confirmed. B2 removes the
close in the same write that advances the journal. B3 releases the
lease only after this transition. Lean relates B2 and B3 to the close
and lease models above, including refusal and both disk outcomes of
a sync error. A journal error stops progress until the previous or
intended record has been read back and successfully rewritten, or
the store has been reopened and validated. A lease error requires
cold recovery. The last row alone cannot acknowledge a poisoned ledger.

Lean proves progress is monotone and a committed boundary cannot run
twice. From any cut in a valid trace, a successful cold reopen followed
by a fully admitted, successful retry reaches the same terminal state.
The [driver](check/recovery_cleanup.py) checks 33,614 paired traces
across 14 states and 49 actions, restarts at all six positions and
compares a separate eight-step journal and lease failure trace. Rattle
checks the 138 distinct projections to the stage counter. Python and
Lean also compare the gate, journal tag, directory, close, custody and
completion observations.

Seven frozen Rust manager tests use a scripted cleanup engine and
check held reservations, ownership, draining, synced rewrites, resume
and the final erase retry. These tests exercise manager behavior
separately. The model assumes identity checks, successful drain,
accepted custody, storage atomicity and externally validated recovery.
The result ends before erasing the cleanup journal and deciding the
candidate claim. It does not cover live multi-engine storage,
several associations in one journal or a C++ counterpart.

## Recovery after partial directory removal

[PartialCleanup.lean](check/recovery/PartialCleanup.lean) models the
retirement intent and its directory. Deleting any subset of children
leaves both present. Repeated removals have the same effect as their
concatenation. The directory must be confirmed absent before the intent
can be cleared. Both transitions project to `Recovery.advance`. The
second part follows two Rust leases across eight snapshots, including
a repeated release. One lease covers the earlier block and the other
covers both. Until the second lease is released it protects both blocks.

The [observations](check/recovery/partial-cleanup.jsonl) come from
two matching offline runs of the C++ storage functions at `37b4ff0a`
and the Rust recovery harness at `cc1e5ef1`. Each run used 15 pairs of
private databases. The same session and checkpoint identified each pair.
After persisting the intent and stopping the writer, the harness removed
a subset of three files. Bits 0 and 1 select two Rust delivery receipts
and their C++ fixture counterparts. Bit 2 selects RocksDB's CURRENT.
The first pair of blocks exercises all eight masks, including an intact
directory. The other seven combinations of block pair and release order
use mask 7. C++ uses the production retirement batch, eligibility check,
directory deletion and record scan. Rust also checks the close records
and lease references. The full local transcript has SHA-256
`109e0ac4d2528a51677b7b551a18abc59dcb1798c88372ceb5f7bd581e1524bd`.

Each row stores the fixture family, height, first lease, mask, remaining
file indices derived from that mask, three C++ readbacks and eight Rust
snapshots. C++ reads the record and directory flags before deletion, on
retry and after erasure. Rust reports the incarnation, cleanup position,
two close states and two block reference counts. Position 0 retains both
intent and directory, 1 retains only the intent, and 2 has cleared it.
Close state 2 records an acknowledged delivery and 0 means absent.

[The comparator](check/recovery_partial.py) checks the frozen projection
against Lean and rejects seven edits. CI replays these observations.
The native databases and drivers remain external. The model assumes an
admitted retirement, an accurate directory check and durable writes.
The experiments inject file loss between processes. They leave live
authentication, concurrent deletion and power failure open.

### Identity checks after a restart

The same [Lean module](check/recovery/PartialCleanup.lean) checks
agreement between the live and cold scans on runtime identity, manifest
digest and inventory digest. All seven transitions require a matching
authenticated runtime. The first three also require each journal entry
to match a released close. Lookup takes the first close with that
delivery ID and checks both generations, both digests and the runtime
bound to the close. A missing or mismatched entry keeps the current
snapshot. The last four transitions follow the removal of the closes.
Their remaining lease obligations are distinct from the close checks.

The model takes the journal links and authentication results as inputs.
It does not infer completeness from a count of matching records. Lean
examples use synthetic labels to exercise both release orders, reversed
lookup order, altered identities and missing or stale bindings. They
require no additional captured data.

A separate offline check at `cc1e5ef1` ran the live teardown scan and
the reserved cold scan in 15 private databases per run. A single
confirmation was insufficient. After both confirmations, the manifest
and inventory digests agreed. The recovery harness used externally
pinned block commitments and the identity checks in
`retired_session_auth.rs`. It checked two bindings per database at
each of the first three transitions. The repository checks the model
and examples. Reconstructing trusted history, proving the source of each
digest and replaying the native harness remain outside those checks.

## Outbound queue admission and dispatch

A pending dispatch reserves space before it reaches the outbound queue.
The collator checks the current size plus pending dispatches against the
hard limit. On overflow the C++ comparison and Rust saturating addition
both classify the queue as full. At capacity the first new foreign transit
stops the scan. Already processed entries, requeues from this shard and
local deliveries do not require an additional slot in this decision.

The [Lean model](check/recovery/Successor.lean) counts visited entries
including skips. It proves that the first unvisited entry is a postponed
foreign transit, that growth counts only admitted new transits, and that
reserved slots are preserved. Recounting a predecessor with a missing
size never raises the validator's hard limit. A recorded size above the
limit allows the old size but no further growth. The model selects the
recorded size first, then a visible count, then a full count for the
same predecessor if a pruned proof requires a fallback.

For dispatch progress the validator uses a separate snapshot after
validated cleanup. Only ordinary and short dequeues count. Neither
immediate delivery nor transit requeue lowers that snapshot. Later
growth cannot cancel a progress check. Missing recorded size disables
this check. The [replay](check/recovery_queue.py) includes the
2,000 → 800 → 2,100 case with a 1,000 dispatch threshold.

* 38,528 decision rows compare Python, Lean, both C++ headers and four
  Rust helper functions plus two collator conditions. The frozen sources
  are f076bc6d and 44ef2486. The main run requires byte-identical headers
  and extracted Rust rules at the selected tips. C++17 supplies the
  unsigned 64-bit alias. Rust requires 64-bit usize. The adapters supply
  decoded tags, authenticated-size presence and route flags.
* 28,086 scans compare Python and Lean on every sequence of up to four
  route masks under six capacity settings. Rattle checks 20 distinct
  cursor inputs. This cursor records progress through a supplied list
  independently of the durable delivery acknowledgments above.
* Eight Rust fixtures cover capacity, policy, descriptor filtering,
  missing sizes, pruned predecessors and the native requeue case.
  Eleven temporary native edits must change exact numbers of rows,
  followed by a clean transcript.

These checks leave the caller's route classification, predecessor
loading, full dictionary validation, concurrent queue updates and the
collator's other stopping conditions outside the proof. Large synthetic
word values test isolated arithmetic independently of configuration
field widths.

## Archive resume and independent progress

A checked masterchain head may be ahead of the shard client. A newly
published head leaves the shard cursor untouched. A shard attempt can
consume only the next linked and durable entry below the current head.
The [archive model](check/recovery/Recovery.lean) uses both cursors
relative to one immutable origin. Masterchain advancement never emits
a shard receipt. The current head can be below the chain length, so an
unsuccessful client attempt uses the full chain length as its no-effect
sentinel. The [Rattle driver](recovery_replay/src/main.rt) composes the
existing `advance` and `transition` contracts to implement this rule.

For arbitrary finite attempts starting with a shard cursor no greater
than the head, Lean proves that both cursors stay ordered and never
regress. Splitting the sequence at any interruption preserves the two
final cursors and all emitted shard entries in order. The previous
shard prefix, new receipts and remaining authorized queue reconstruct
the masterchain prefix and its charges. Under globally distinct
transaction IDs, the posted prefix has no duplicates and is disjoint
from the remaining suffix. The model assumes durable cursor observations
and an authenticated link decision.

[Round 14](check/recovery_archive.py) compares 1,408 single attempts
between Lean, the checked Rattle executable and a Python oracle. These
include all cursor pairs through size four, stale and future positions,
missing linkage, interrupted persistence and eight u32 boundary cases.
Six comparator edits must be rejected before restoration. Two further
archive runs and two events in the outbox edge trace exercise decimal
selectors with leading zeros. Both drivers must select the master or
shard branch and the durability flag by numeric value for both `00`
and `01`. Two additional inputs check `+1` against the unsigned Rattle
reader. The Lean driver checks all unsigned fields before use. Eight
malformed invocations must return the expected errors without producing
a receipt.

The pinned Rust test binary then exercises nine isolated cases.

* Six archive-import tests include two successive packages for heights
  1–2 and 3–4. The importer must consume each source package and persist
  the exact last-applied block ID after a full database reopen. Other
  cases exercise rollback, boundary history, refusal of skipped checks,
  gaps and shard links to the authenticated masterchain.
* Three restore tests import height four and retain a shard cursor of
  2, 3 or 0. A healthy head must remain ahead of the shard client. A
  forced restore or damaged head must refuse truncation and retain the
  restore marker. The fixtures check the recorded head, shard cursor,
  persistent-state and archive collection cursors, data history and
  archive package inventory after each attempt.

Each native case uses its own temporary root. The native checks rely on
the assertions in the pinned tests. They provide separate observations
of the archive and restore paths. No single proof links every native
write to the model. Successful truncation after a repair veto, restarted
network delivery and the interpretation of client-specific archives
remain outside this evidence.

## Envelope accounting across a checkpoint

[Envelope.lean](check/recovery/Envelope.lean) follows one immutable message
through enqueue, receipt, the destination block referenced by acknowledgement,
and removal. These are ordered observations. Several may coincide. The
reference height does not give the local arrival time of an acknowledgement.

* Flow accounts for value and the remaining forwarding fee. A physically
  retained entry after receipt contributes zero to the pending amount.
* Dynamic accepts exactly the flags between two ordered stages. Its fold
  reconstructs the stage at each height for a supplied ordered schedule.
* Resume accepts arbitrary finite event lists. Starting at zero and finishing
  at four implies exactly one receipt. At every split, running the prefix
  then the suffix from its saved stage gives the same result as one pass.
  The receipt contributions to amount and fee sum to one payment. Replaying
  a segment containing a receipt after it has already run is rejected, even
  with intervening events. Empty observations can repeat.

This assumes stable identity, amount and fee, and a checkpoint that commits
the stage and financial effects together. It does not prove that a node
persists them atomically, that messages arrive, or that observed queue keys
are unique. The batch sum counts list occurrences. The example covers a
retained entry, a combined acknowledgement and removal, and a rejected
second receipt. Run `lean -DwarningAsError=true check/recovery/Envelope.lean`.

### Which height is safe to replay from?

For a supplied master-to-shard dependency table, Cut.cut computes the
greatest master height whose entire prefix fits both local cursors.
It stops at the first unmet dependency even when a later entry has a
lower requirement. Genesis must be covered. Both local cursors must
describe contiguous applied prefixes on the same fork.

The indexed adapter Resume.consume checks the event against the
canonical observation for the supplied height before skipping an
overlap. It rejects gaps and conflicting flags. The underlying
unindexed transition still rejects a repeated receipt. Cut.resumeFrom
proves that contiguous canonical replay from or before the next index
reaches the new complete stage when both cursors advance or stay fixed.
Cut.account counts settlement only between the two complete heights.

For example, if heights 17, 18 and 19 require shard blocks 36, 42
and 45, and earlier requirements are at most 36, master cursor 19
and shard cursor 41 cover height 17. Applying shard block 42 raises
coverage to 18. The total transaction count across the two local
cursors can stay unchanged while the complete prefix gains transactions.
These proofs assume the dependency table, canonical events and saved
stage are correct. They do not derive those inputs from disk, detect
fork changes or check equality of message bytes.

### Transactions outside the complete prefix

The Ledger section of [Envelope.lean](check/recovery/Envelope.lean)
filters a supplied list of transactions by the master and shard cursors.
For instance, a master block can already be applied locally while its
required shard block is still missing. Counting the transactions on both
local chains can therefore overstate the size of the complete prefix.

* Ledger.split partitions any additive natural-valued observation such
  as fees or transaction counts. With nondecreasing dependencies and
  advancing cursors, Ledger.forward accounts for newly covered rows.
* Given distinct input IDs, each part retains that property and the two
  parts have no ID in common. Ledger.duplicateWitness shows why this
  assumption matters.
* Each filter preserves relative order. Appending the outside list to
  the covered list can change the original order. Ledger.restore uses a
  membership bit for every input row to reconstruct the original list.
  Missing or surplus rows can cause reconstruction to fail.

The order and transaction identifiers are inputs. These results do not
infer a global execution order from two chains, validate the contents
of a row, or assert that a node stores this membership mask. The proof
covers a master chain and one shard with the same assumptions as Cut.

## Rescanning committed shard references

[Recovery.Rescan](check/recovery/Recovery.lean) relates two ways of
handling a reference to a block with an existing handle. In 31cad433
the shard client skips an applied handle in
`rtos/src/full_node/shard_client.rs`. Ordinary engine application also
skips it in `rtos/src/engine_operations.rs`. The corresponding checks
in 60298de3 have the same guards. Pre-application has a separate state
condition and is outside the equivalence result.

For a serial scan of one immutable history, positions start at zero.
The initial cursor counts committed entries and must be in range.
Each observation supplies a position, an item, the applied bit and a
durability bit. Use an item that identifies the entire effect, including
its block identity. The validity check compares it with the history,
rejects gaps and requires the applied bit to match the current prefix.
Durability describes what survived recovery. A successful reply alone
cannot establish it.

* The selection of new durable work equals the ordered suffix emitted
  by Recovery.replay. Given the same initial cursor and history, two
  valid scans that commit the same number of new items commit the same
  list in the same order.
* At any cut, inserting a valid sequence of old references or attempts
  without a durable effect preserves the suffix's validity, the final
  cursor and the committed list.
* Folding that list from the saved state yields the same state as
  folding the full committed prefix. Charges add across the cut. If the
  prefix has distinct effect IDs, the new list cannot repeat a receipt
  from the saved prefix.

Six compile-time checks cover the two selectors, an interrupted retry,
a conflicting old item, a gap and a stale applied bit. The proof assumes
the supplied observations are accurate. It does not derive them from
database writes or cover concurrent changes to a handle, missing parents
or network delivery.

## Reading the applied bit after restart

[Recovery.Applied](check/recovery/Recovery.lean) connects the applied
bit of a block handle to the serial rescan model. The first eight bytes
of a stored handle encode a little-endian word. Bit 10 of the high
32-bit flags field is bit 42 of that word, or mask 4 in byte 5 counting
from zero. The low 60-bit serialization mask, optional removal of the
unsaved state flag and restoration of the full identity flag all preserve
this bit. Six compile-time examples also pin the constants.

In 31cad433 the relevant paths are `rtos/storage/src/types/block_meta.rs`
and `rtos/storage/src/block_handle_db.rs`. The high flags and applied bit
also occur in 60298de3. The current serializer can clear the separate
state flag until the state is saved. Ordinary application can enqueue
a handle before the write becomes durable. The pending example shows
why an in-memory bit alone cannot establish the cold value.

Each position in the model denotes one verified block identity. The
initial cursor must be in range and the disk bits must describe exactly
that committed prefix. Positions without a record have a clear bit.
Every observed reference requires a loaded handle for the same item,
a position no later than the cursor and a bit matching the cold value.
The next snapshot must agree at every applied bit with the visible
write, or preserve those bits when the attempt did not survive.
The model permits changes to other metadata.

Under these conditions the scan is valid and the final snapshot records
exactly the resulting prefix. Folding the new commits from the initial
checkpoint produces the state of that prefix. Conversely, each valid
scan has at least one such sequence of abstract snapshots. This does
not prove that a particular writer implements those transitions.
Identity checks, accurate visibility observations, synchronization,
concurrent updates and agreement with the separate state database
remain outside this proof.

### Saved state and formal application

[Recovery.Ready](check/recovery/Recovery.lean) distinguishes the state
bit (36), applied bit (42) and saved bit (48) of the handle word. Cold
serialization clears the state bit when a state is unsaved. It preserves
the applied bit. The table predicate means the matching state is readable
at that position. A saved bit alone supplies no evidence of that lookup.

For a fixed history, an exact initial applied prefix and the visible
writes required by `Recovery.Applied.Trace`, `afterRestart` proves an
equivalence. The positions that are applied and have readable cold state
form exactly the final applied prefix if and only if each position in
that prefix has the state bit, saved bit and matching table entry.
Positions beyond the prefix may already have state. In particular,
`preApplied` exhibits a saved state with a clear applied bit. The
`ordinary` theorem checks that the engine can skip pre-application there
while ordinary application still runs.

For example, in twelve isolated ordinary restarts at revision `31cad433`,
the final pre-applied shard changed from upper handle bits `0x30115` to
`0x32515` after one application. Its state and queue bytes were unchanged.
These observations do not establish visibility for arbitrary writers or
retention during concurrent collection. The missing-table and unsaved
examples describe abstract inputs without asserting production reachability.

### Retaining required state

[Recovery.Retain](check/recovery/Recovery.lean) separates the set of
positions a reader needs from the set of positions in the applied
prefix. The model takes the write order, eligibility, initial selection,
deletion recheck and successful synchronization as inputs. The candidate
prefix stops at the first ineligible position. A failed synchronization
leaves the table unchanged. Selection and the later recheck must both
authorize removal.

For a fixed exact applied prefix, `retainedIff` characterizes any finite
sequence of these deletion cycles. All required positions in the prefix
remain usable exactly when they were usable initially and no cycle
removed any of them. Other positions may already be absent. The theorem
holds with a fixed read set and unchanged handle words. It excludes
reinsertion, regeneration and a moving prefix. The separate `restart`
result starts from a serial rescan and an initially persisted prefix.

In two offline histories at `31cad433`, a controlled policy reduced the
state tables from 21 and 26 entries to 17 and 22, then 15 and 20.
Retained handle flags alone did not establish a successful table lookup.
The model does not derive the live collection policy or its protected
positions from production node progress.

### Checkpoint limits and required reads

[Recovery.Floor](check/recovery/Recovery.lean) takes the matching
checkpoint height for each logical position as an optional input. Only
a height strictly below a matched limit is eligible. Equality and an
absent match both protect the entry. The physical write order used by
collection can differ from both position and height.

For an exact applied prefix and a fixed read set, `coveredReads` requires
every cycle to respect the limits at the required positions inside that
prefix. Under this assumption any finite sequence of deletion cycles
preserves whether the read set is served. This includes an initially
incomplete table. `reads` also gives a sufficient condition after a
serial rescan starting from persisted state.

For advancement from height f, the model checks the unsigned 32-bit
sum and requires the head to exceed f + 1024. It separately checks
rotation, minimum reference, key, client and keeper bounds. The result
of the expiry comparison is an input. The model does not implement
floating-point time or derive the shard lookup.

Two offline histories at `31cad433` had head heights 11 and 14. They
kept the genesis limit under ordinary maintenance. To test recovery,
the fixture separately installed checkpoints 3, 5 and 6 from each history.
The production restart path restored those limits and applied the policy.
These short histories cannot demonstrate autonomous advancement on a
long chain.

## Finite neighbour queues

[NeighborQueue.lean](check/recovery/NeighborQueue.lean) models the scan in
`ab768332` at `rtos/src/validator/validate_query.rs` lines 5792–5865 and
the pending trees in `out_msg_queue.rs` lines 2035–2175. Each message
has an ordered time and identifier, two processing flags and an import
flag. Processing must persist across the update. Newly processed entries
must fall within the declared position. The counter starts at the number
of marked imports plus any excess. Natural numbers assume no overflow of
the native counter.

For any finite, strictly ordered queue, `walkIff` relates early exit to
checking every message and having no excess imports. The zero-time
sentinel disables the position test. Six guards cover the sentinel,
an exact match, surplus, underflow and both sides of a same-time tie.

For a complete trace, `complete` preserves leaf multiplicities and
`ordered` gives nondecreasing positions. At equal times a branch must
expand before a leaf can be emitted. Strict order additionally requires
unique positions. With lower bounds on branch times, `allRoots` constructs
a trace via sorting and applies the scan result. The construction leaves
native insertion order, root enumeration, decoded metadata, per-message
flags and the source of the counter as separate verification obligations.

### Imports after a partial traversal

A successful scan can stop before the iterator is exhausted. An empty
prefix alone cannot justify success at a nonzero claim. The `early`
predicate accepts the zero-count, zero-time shortcut or an explicit
stop at the last visited message with no balance left. `earlySound`
shows that any continuation gives the same result and visits exactly
this prefix. Conversely, `earlyComplete` recovers this predicate from
every accepted walk that leaves messages unread. Six additional guards
include a premature end and a spurious read past the stopping point.

The full-queue result `lookupWalk` requires lookups for all marked
imports. For an early stop, `earlyImports` instead requires matching
counted records only for checked imports in the observed prefix. The
lookup uses the identifier as a key and determines time through the
record's envelope. The starting count is the length of the filtered
record list. The conclusion compares multisets of identifiers, so
duplicates and unrelated entries cannot be hidden by equal cardinality.

This second result uses `PartialTrace` for the observed steps. Each
expansion preserves both children and the other pending roots. Each
emission satisfies the local order and time bounds. A sorted remaining
forest with valid branch bounds supplies a continuation via `hasTrace`.
The proof still assumes unique positions and legal processing changes
over the entire original forest. It gives no evidence that the native
iterator actually decoded every root or that the atomic counter was
loaded from the specified record list.

### Inserting children into the pending stack

[QueueFrontier.lean](check/recovery/QueueFrontier.lean) models the
comparator and insertion path in `ab768332` at
`rtos/src/validator/out_msg_queue.rs` lines 2036–2082 and 2138–2162.
The vector is stored in reverse pop order. Equal times compare prefix
widths first. Only full 352-bit keys compare the trailing 256-bit
identifier. The projected order allows ties between branches.

For each insertion it suffices to check the two immediate neighbours
where present. The left child enters first. The right child's position
refers to the resulting stack. The theorem `frontier` propagates order
and valid time bounds through any finite sequence of such updates.
The theorem `popImports` applies the early-stop result using the initial
stack and these local checks. It retains the assumptions about distinct
positions, legal status updates, counted records and lookups.

The snapshot checker builds a proof of a complete traversal from a
decoded node table, stacks and insertion positions in pop order.
Child references are one-based. It checks both child trees and compares
the reconstructed stack to the next frame. The eight guards exercise
a complete traversal, a bad time bound, a wrong position, an out-of-range
position, a missing frame, ties and both sides of the branch/leaf order.
This does not certify the native binary search, raw label decoding,
selection of neighbour roots or correspondence of every native call.

### Queue labels and key width

[QueueLabels.lean](check/recovery/QueueLabels.lean) follows the ordinary
cell path of `ab768332` in `block/src/dictionary/mod.rs` lines 114–165
and 206–220, and `block/src/cell/slice.rs` at line 800. For short, long
and repeated-bit labels, the round-trip proofs allow an arbitrary tail.
In particular, the encoded time after a label remains available to read.
A zero bit budget uses a zero-width length field. The natural-number
width model applies to queue budgets of at most 352, within the native
16-bit conversion range.

Every successful decode consumes at most the current key budget.
Each branch appends one direction bit before its child's label. Starting
at 352, the remaining budget plus the accumulated width stays constant.
The budget strictly decreases across each edge. A leaf has exactly 256
identifier bits after the 96 routing bits.

For trees constructed with the minimum-time augmentation in
`block/src/outbound_messages.rs` lines 189–201, `builtFits` and
`builtGood` discharge the width and time-bound conditions used by
QueueFrontier. This is conditional on the construction relation.
The parser starts with bits from a readable cell. It does not verify
cell loading, pruning, neighbour selection, root completeness, leaf
payloads or whether arbitrary stored timestamps follow the augmentation.

### Selecting neighbour roots

[QueueSelection.lean](check/recovery/QueueSelection.lean) models
`ab768332` at `rtos/src/validator/out_msg_queue.rs` lines 2084–2125 and
`block/src/dictionary/mod.rs` lines 1971–2032 and 2046–2074.
The manager skips disabled neighbours. The state constructor uses
all supplied states, represented by setting each enabled flag to true.
An empty dictionary or a missed prefix contributes no root.

The model retains the accumulated key at each node. A query ending
inside a compressed label keeps the entire subtree. A longer query
can descend at most one branch. Rewriting the projected root with
its full accumulated label preserves its key and remaining budget.
The witness uses the long encoding, without requiring a particular
native choice between equivalent encodings.

For enabled inputs with valid child links, full leaf identifiers and
minimum-time augmentation, `rootsExact` gives the same message list as
filtering every leaf by its complete key, including multiplicities.
`completeSelection` preserves that multiset through sorting and a full
trace. `selectedImports` relates counted keys to newly processed messages
in the filtered input after an early exit. It still requires a sorted
permutation of those roots, valid local insertion positions, unique
message positions, legal processing transitions, accurate counts and
matching lookups on visited imports.

The result concerns the supplied sources and query. It leaves the live
neighbour set, shard-key derivation, decoding of payloads and consistency
of the stored augmentation to the caller. Combining snapshots from
different heights need not satisfy the uniqueness assumption.

### Counting imports across blocks

[QueueHistory.lean](check/recovery/QueueHistory.lean) lifts the per-block
walk from `ab768332` at `rtos/src/validator/validate_query.rs` lines
5792–5865 to a finite sequence in a single processing domain. Keys
identify messages throughout that domain. The model requires legal
transitions, strictly ordered positions, an accepted walk with an
accurate import count, and a consistent key-to-time mapping for the
checked imports in the visited prefix.

For a given key, `carry` retains the previous processing flag through
gaps. Each observation must start with that flag and never undo it.
Under this condition `importBalance` proves that the initial flag plus
the number of imports equals the final flag, interpreting true as one.
The result covers histories starting with processed messages and ending
with pending ones. A key paid before any cut cannot be paid after it.

The executable `settled` test has a narrower purpose. It checks histories
where every observed key starts unprocessed and finishes processed.
`settledExact` then gives one import for each observed key and zero for
any absent key. The guards distinguish gaps, pending items, repeated
payments, rollback, wrong keys, count mismatches and repeated positions.
This does not establish the processing domain across shard splits or
merges, the completeness of supplied blocks, or eventual delivery.

## Import classes at the queue cutoff

[QueueKinds](check/recovery/QueueKinds.lean) counts final deliveries and
transit records separately. Other descriptors do not increment the counter.
For an exhausted scan or an accepted stopping prefix, the consumed records
are a permutation of the counted descriptors under the block-local matching
conditions in Bound. These require unique visited positions and matching
identifiers, times and envelopes for newly consumed items. The early
return theorem permits any unread suffix. It gives no completeness
guarantee for data outside the observed prefix.

The sample uses the same message position in two blocks. The first block
forwards the message and the second delivers it with a different envelope.
Deduplicating by position across blocks would discard one receipt.
Arithmetic uses natural numbers and assumes the native counter fits.

## Checking receipts against the observed prefix

[QueueReadback](check/recovery/QueueReadback.lean) takes two views of
one block. Each import descriptor has a selected time. Each visited
queue entry carries an observed envelope. The model takes the emitted
time when present and otherwise uses the creation time. The local replay
checks time selection before passing the timed descriptors to the audit.

The audit checks distinct visited positions and matches each new receipt
by identifier, time and envelope. It also checks the count and the stop
condition. These checks imply the matching conditions of QueueKinds.
Even two different positions in this block cannot justify new receipts
for the same identifier because both lookups must return the same time.

For a sequence of admitted blocks, descriptor and observation lists
agree up to permutation, preserving multiplicity. Resuming at the first
uncommitted block of the same immutable input preserves the concatenated
descriptor list. Choosing that boundary correctly, committing atomically
and establishing coverage beyond the observed prefix remain external
obligations.

## Recovery boundary from observations

[QueueBoundary](check/recovery/QueueBoundary.lean) groups blocks by
checkpoint. Each group carries four supplied observations about cursors,
state readback, archive packages and block handles. The boundary is the
longest initial run for which all four checks hold. A later complete group
cannot bridge a gap. Checking that initial run again preserves it.

For an admitted history, the imports on either side concatenate to the
original descriptor log and match the observed receipts up to permutation.
Keeping the old complete prefix intact while replacing the suffix preserves
its log and appends only the newly complete part. Repeating the same block
history with the same completion decisions yields the same prefix log.

These are properties of supplied observations. A missing package can leave
a group unconfirmed even if a receipt has already been written. The boundary
alone cannot authorize replay, establish durable writes or prove service
availability. Native probes and storage atomicity remain outside this model.

## Paired restart observations

[PairedHistory](check/recovery/PairedHistory.lean) compares two snapshots
against one fixed catalog ordered by first inclusion height. It checks
the ordered identities, including opaque state roots, and applied bits
22 and 10 respectively. The C++ scan may trail its shard cursor. Four
Rust progress values must agree with that cursor. Both initial and
garbage collection heights in the C++ fixture are zero.

Start with a successful paired read and pass its second result to
`collect`. Every subsequent cut must succeed and the heights must be
nondecreasing. Repeating a cut contributes no blocks. For any finite
accepted trace, appending the deltas to the initial history reconstructs
the last prefix, including delivery order, fee sum and root sequence.
Projected identifiers remain distinct if they are distinct in the catalog.

The catalog supplies the transactions and effects. This proves a property
of the observations. It assumes a shared history and does not establish
exactly-once execution inside either node or recovery across forks.

## Outstanding messages after restart

[PairedEffects](check/recovery/PairedEffects.lean) projects the same
accepted trace onto internal sends and receipts. It computes outstanding
labels in emission order. The queue check requires distinct labels and
exact membership, allowing a different enumeration order.

When both observed queues pass this check, a previously queued label
disappears exactly when it is received in the new segment. Uniqueness of
receipt labels in the common history then implies one such receipt.
Previously received labels cannot reappear in a matching final queue.
With unique sends and receipts and a source for every receipt, the
pending and received labels partition the sends.

These are statements about the projected history. They do not derive
a native queue from storage, establish eventual delivery or count how
many times a process executed an instruction.

## Payments across paired reads

[Once](check/recovery/Once.lean) groups transaction rows by a fixed
block predicate. A later read can grow both groups, so the difference
takes a suffix from each group separately. Given a successful paired
read and collection, consistent outstanding labels at both endpoints
and unique receipt labels in the final history, each old pending label
that disappears has exactly one new transaction with that source.
An already credited label has no new payment. The source map is given.

[Frontier](check/recovery/Frontier.lean) checks a physical list after
removing entries marked as already credited. It requires unique sends,
unique receipts with sources, a correct marker on every physical entry,
the retained list in emission order and a balanced count. These checks
recover the exact outstanding sequence. A stale physical entry can remain
without adding another payment.

[Schedule](check/recovery/Schedule.lean) also allows a different physical
order if the retained labels are distinct and all come from sends.
The other marker, receipt and count conditions still apply. In that case
the result is a permutation. First visits of initially pending labels
resume at a cut by excluding labels seen before the cut. Assume that
each initially pending label occurs in the visit stream exactly when it
was credited in the interval. The first visits then enumerate removed
labels up to permutation. With final receipt uniqueness, the linked
transaction rows are a permutation of those obtained in old queue order,
with one row per removed label and the same total fee.

A two-block example checks a repeated read, a stale receipt, reversed
payment order and a repeated visit. It also rejects inconsistent markers,
missing labels and duplicates. These checks use a supplied catalog,
visit stream and projections. They do not derive the visit condition
from a native queue or prove that a process executes a transaction once.

## Checking the visit condition

[Coverage](check/recovery/Coverage.lean) derives the interval condition
in Schedule from a check on each block in one immutable catalog. The
caller supplies the queue readback for each block, a consistent mapping
from message identifiers to labels, sends and transaction sources.
The visit stream comes from the recorded queue prefixes. Its order and
length are independent inputs to the payment check.

For each block, QueueReadback checks the counter, stopping rule and
matching descriptors for newly processed visits. Each counted descriptor
must have a payment in that block. Each payment needs a counted descriptor
or a send in the same block. Every visit that is not newly processed
must have a payment in the earlier ledger. This excludes an unpaid
stopping visit or a transit import without a corresponding payment.

A label outstanding at the first read has no earlier payment. If sends
are unique, no later block can send it again. The two block checks
therefore imply that a visit to this label in the interval occurs exactly
when it is paid there. Given successful paired reads and collection,
matching queues at both ends and unique sends and receipts in the
catalog, `checkedCost` recovers the same payment rows up to permutation,
the same count and the same total fee in both orders.

The example includes an immediate payment, an old visit, a new payment
and a repeated read. The proofs assume the observations and mappings
above. They do not derive them from storage, establish a native visit
order or guarantee recovery after an arbitrary failure.

## Payments for distinct imports

[ObservedLabels](check/recovery/ObservedLabels.lean) checks the label map
on identifiers in counted imports and visited prefixes of a given history.
The same identifier may appear repeatedly. Different observed identifiers
must have different labels. This finite check allows any behavior outside
the observed set.

With `checkedBlocks` using `credited src` and no repeated credit label
in the history, each counted import's label selects exactly one transaction
in its block and the same single transaction in the ledger. Without label
separation, two fresh imports can share that one transaction, as the
one-payment example shows. With separation, different imports select
different transaction keys. Reading in import order recovers the original
label sequence and preserves its length, even if ledger order differs.

These results assume the supplied views, source mapping, event lists and
prior credits. They concern counted imports in a finite history. They do
not require all visits to be paid, establish eventual delivery, or verify
that a native identifier was read correctly.

## Receipt sources

[Receipts](check/recovery/Receipts.lean) takes one row per transaction,
including the transaction key and fee, inbound kind, special flag and
message label. In this projection only ordinary immediate (`I`) and final
(`F`) inputs produce credits. A special flag excludes either kind. Missing
inputs and all other kinds produce no credit.

The rows must reproduce the ledger in order with distinct transaction keys.
For each credit, looking up its label must lead back to that transaction key.
This round trip rejects two different transactions claiming the same label.
The resulting source map recovers each row's credit and yields a ledger
credit sequence without repetitions. Given the block checks, each counted
import selects a row with that label and the same single payment in its
block and the ledger. Label separation still applies to the result about
distinct payment keys in import order.

The caller supplies the row fields, block views, sends and earlier credits.
The check does not decode native transactions or validate fee calculation.

## Validator fees across restarts

[Carry](check/recovery/Carry.lean) checks a masterchain and one shard in
first-inclusion order. Each master block precedes the shard blocks that it
first includes. Every catalog entry requires a fee row with the exact
ordered transaction keys and fees. Each chain carries its own validator
fee balance. Collected fees equal transaction fees plus inward fees,
creation rewards and imports in this zero-burn projection.

A master block opens the amount of imported fees to match. Each shard
block in its group reduces that amount by its collected fees. The next
master block requires zero unmatched imports. Shard blocks have no imports
or recoveries. The projection checks consecutive heights on both chains.

For an accepted catalog starting at master height zero and ending with
zero unmatched imports, every paired read ends at a cleared boundary.
Over any successful sequence of later reads, the starting master fee
balance plus the new transaction fees from both service partitions, inward
fees and creation rewards equals the ending master balance plus recoveries.
The shard balance increases by the imports. This counts fees from the shard
once. A partial group retains the unmatched amount when resumed.

The model takes a fixed catalog and decoded fee fields. It does not derive
the inclusion schedule, validate the completeness of the catalog, compute
a burn rate or model a physical crash. Arithmetic uses natural numbers.

## Deriving the first-inclusion catalog

[Inclusion](check/recovery/Inclusion.lean) takes two separate sequences of
decoded state updates and initial points for a masterchain and one shard.
Each point includes a height, block label, state label, account balance
and validator fees. Successive updates must agree on the full point.
The master records include the shard descriptor height and block label.

Each master record takes the next shard prefix through its descriptor
height. The last included shard block must match that descriptor. With no
new shard blocks, the old tip must match. All supplied blocks must be used.
Filtering the resulting catalog recovers both input orders. Each shard
record receives the height of the first master descriptor covering it.

The model builds the fee table and checks Carry on that catalog. The
starting account balances plus incoming value and recoveries equal the
ending account balances plus outgoing value, transaction fees and inward
fees. The service order preserves the transaction lists within each chain.
The paired restart result now uses the generated catalog.

The zero-burn and single-shard limits of Carry still apply. The input
chains, labels, balances, messages and descriptor fields are supplied.
This check does not prove how a node chooses a descriptor, decode blocks,
authenticate labels or establish that an archive contains every block.

## Bounded value flow

[ValueFlow.lean](check/recovery/ValueFlow.lean) checks the two sides of
a block's value flow and the change in validator fees separately. The
incoming side adds the starting account balance, imports, imported
fees, creation reward and recovered fees. The outgoing side adds the
ending account balance, exports and collected fees. The old validator
balance plus collected fees must equal the new balance plus recoveries.

For a chain of entries, `allRows` characterizes a successful checked
walk by the existing inclusion walk together with strict range checks
on all four sums at every block. All terms are nonnegative, so a bound
on a sum also bounds each intermediate addition. Where all four sums
fit in 120 bits, `assembled` connects both the 120-bit and 256-bit
checks to the same final points of the first-inclusion catalog.

Increasing imports and collected fees together by one preserves the
block equation when the new sums fit. It breaks the validator balance
equation for unchanged states. The guards also cover an exact upper
limit, a repeated block and separate changes to imports and exports.

This comparison assumes decoded native currency, zero minting and
zero burning. The widths model successful arithmetic on that domain.
The proof leaves decoding, extra currencies, native error ordering,
state persistence and the selection of descriptors outside its scope.

## Mint and burn amounts

[Amounts.lean](check/recovery/Amounts.lean) compares the ten native
amounts in a decoded value flow. On inputs where each side sums to less
than 2^120, the 120-bit and conservative 256-bit models agree with
natural-number equality. The 120-bit cap applies to the aggregate even
when individual fields fit. A nonzero mint exercises this arithmetic
interface only. Parameter 7 mints extra currencies, outside this model.

The `settle` predicate checks the block equation, validator fee balance
and net collection. When the prior point, height and fee labels agree,
zero mint and both burns zero give exactly the earlier `update` test.
For general amounts, `ledger` relates the same checks to the change in
accounts plus validator fees. Both fee totals must also fit.
Under net collection, fee burn cancels from the account equation.
The separate burn still reduces funds and cannot be relabeled fee burn.

For the masterchain fee calculation, `closing` uses the existing
[BurnFlow](check/block/BurnFlow.lean) agreement on expected and collated
fees. It requires the checked projection of transaction, inward, imported
and created fees, a matching expected pair, imported creation at most
imported fees, gross below 2^120, positive denominator and numerator
at most 256 and at most half the denominator. The example with loss 2
and collection 7 uses a model fraction of 1/2. The actual configuration,
imported creation, separate burn and decoded fields remain inputs.
These statements do not establish deployment reachability, currency
decoding, block admission or persistence.

## Payment prefixes after restart

[Prefix.lean](check/recovery/Prefix.lean) assumes that the transaction
rows satisfy the [receipt checks](#receipt-sources) against a complete
history formed by appending more blocks to an earlier history.
The cut counts transactions in the earlier blocks, including rows that
carry no ordinary credit. It can fall at zero, at the end, or on either
side of a block without transactions.

A label credited in the earlier rows keeps its first owner after append.
The earlier rows alone satisfy the receipt checks for those blocks.
Using only those rows to reconstruct the earlier payment source gives
the first part of the complete credit sequence. Appending credits from
the remaining rows produces the complete sequence in order, with no
earlier label credited again.

This is a statement about the observed ledger. Matching service replies,
correct decoding, the block order and the actual recovery cut still need
independent evidence. The argument does not count internal executions
or guarantee delivery of a pending message.

## Repeated payment reads

[Reopen.lean](check/recovery/Reopen.lean) checks a sequence of snapshots
without supplying a final catalog in advance. Each snapshot holds an
ordered history and its receipt rows. Each step checks consistency of
the later receipts with the later history and compares both prefixes.
The block cut uses the earlier block count. The row cut uses the number
of transactions in those blocks, including transactions without a credit.
Comparing the rows also catches changes to an old input kind that leave
the transaction key, fee and payment label intact.

The scan returns the final snapshot and all newly observed rows, or
fails as a whole. Repeating any observation in place preserves this
result, including failure. On success both endpoints are consistent and
the final history extends the initial history. Equal block counts imply
identical snapshots and no added rows. Otherwise the added rows account
exactly for the change in transaction fees. Their ordinary credits
extend the original payment list in order without repeating a label.
The combined transaction keys are distinct.

These checks operate on supplied observations. They do not reconstruct
missing responses, verify that the first snapshot contains all expected
blocks or establish atomic storage or internal execution counts.

## Queued native value

[QueueValue.lean](check/recovery/QueueValue.lean) checks a decoded block
with zero mint and burn using the bounded account and validator fee
equations in Amounts. Each parcel carries message and envelope identifiers,
principal, remaining fee and creation time. The check partitions the old
queue into retained and removed entries and the new queue into retained
and sent entries. Both comparisons preserve multiplicity. Distinct message
identifiers across the old queue and new sends ensure that a removed
identifier is absent from this block's new queue.

The incoming and outgoing totals must match final receipts and new sends,
respectively. Inward fees must equal direct charges plus remaining fees on
final receipts. Funds include accounts and queued principal and fees. For
one block, ending funds plus transaction fees, direct charges and removed
value equal starting funds plus recovery and final principal. The same
equation holds along a chain with identical adjacent points and queues.

For two such chains, if all removals match all final receipts as multisets
of complete parcels across the combined interval, ending funds plus
transaction fees, direct charges and remaining fees on final receipts
equal starting funds plus recovery. Local checks alone cannot establish
this match. The model takes decoded fields and event classifications as
inputs. It does not prove routing order, eventual delivery, global
uniqueness or storage durability.

### Queue history and final receipts

[ParcelHistory](check/recovery/ParcelHistory.lean) lifts the block checks
above to two linked histories, each with its own initial queue. On each
chain the initial parcels and new sends are a permutation of the final
queue and removals. Message keys on the supply side are unique exactly
when final keys are unique and no removal is sent again under the same key
in a later block. Combining the two uniqueness results also requires
disjoint supply keys across chains.

With unique combined supply keys, it suffices to find each removed parcel
among the final receipts and bound the receipt count by the removal count.
The match includes both identifiers, principal, remaining fee and creation
time. The proofs recover the full permutation, show that keys across both
ending queues and the receipts are unique, and derive the two-chain funds
equation above. Local block checks can still accept a later reissue or a
receipt with a changed envelope. The examples exercise both distinctions.
These results concern decoded records and do not establish event order
between chains, delivery, persistent recovery or authenticity of labels.

### Reopening a ledger while queues drain

[Restore](check/recovery/Restore.lean) combines Reopen with ParcelHistory.
Two paired readbacks must refer to one catalog and the endpoints of a
successful scan. Equal shard progress then leaves the snapshot unchanged
and emits no rows. When progress advances, the extra transaction keys
and fees are exactly the ledger of the newly included block suffix.

For two linked chains with no new sends and empty ending queues, removals
are a permutation of the initial parcels. Suppose their message keys are
distinct, all removed keys are paid in the final snapshot, and every new
credit comes from a removal. The additional credits are then precisely
the initial keys missing from the earlier paid list, up to permutation.
An already paid message may still be queued. Its removal creates no second
credit. The fee increment is the sum over all additional transaction rows.

The queue conditions and the readback inputs must be supplied separately.
The proof neither guarantees eventual payment nor derives snapshot
availability, source authenticity or the number of internal executions.

### Repeated reads after renumbering

[RepeatRead](check/recovery/RepeatRead.lean) uses the
[shared path view](CELLS.md#shared-paths-after-renumbering) and a single
function from that view to a snapshot. Given a certificate in both
directions, inserting the second packet immediately after the first
leaves the scan unchanged for any earlier and later snapshots. This
covers failure as well as the final snapshot and additional rows on
success.

The projection must use the same external context for both packets.
A production reader that also consults physical offsets or an evolving
transaction log needs a separate argument that its snapshots agree.
The proof does not establish atomic storage or count native executions.

## Snapshot projection

[Project](check/recovery/Project.lean) reads the workchain and height
from an ordinary full shard state header at a selected root. The model
uses chain codes 0 and 1 for the masterchain and workchain zero. This
partial header check assumes a well-formed state. It follows the first
reference and looks up a supplied queue by physical slot. A ticket
supplies the inclusion height, label and ordered transaction rows.
Given a bidirectional frame certificate, equal root indices and tickets,
and equal queue lookup results at corresponding slots, both projections
yield the same block and rows or both fail. Pairing sources in order
preserves the entire optional snapshot. After a successful projection,
inserting the paired snapshot immediately after it preserves the scan
result, including a later failure.

[InclusionMeta](check/recovery/InclusionMeta.lean) uses one catalog
of block labels and transaction rows keyed by chain code and height.
Its list of workchain tips starts at masterchain height one. A positive
masterchain height supplies its own inclusion height. For a positive
workchain height the first covering tip gives the inclusion height.
Both must lie within the supplied prefix. Earlier tips are strictly
lower than the requested workchain height and appending more tips
preserves a successful first match. Two successful ticket lookups
from this catalog at corresponding roots discharge the ticket equality
premise. The queue correspondence is still required.

The catalog and queue tables are external inputs. Lookups use the
first matching key. Applying this to a history requires consistent
block and state labels, a complete unbranched sequence of descriptors
for one unsplit workchain, correct transaction decoding and faithful
queue extraction. These proofs do not authenticate a catalog, establish
storage durability or infer successful reads from missing entries.

## Pending queues

[Pending](check/recovery/Pending.lean) reads the outgoing queue from the
first reference of the selected state. It traverses the augmented dictionary
in left-to-right order using the existing label decoder. At each leaf it
reads a 352-bit routing and message key, the leaf augmentation and enqueue time,
and the remaining forwarding fee from a referenced envelope. The scan
uses the message and envelope labels, leaf augmentation and remaining fee.
On a well-formed queue, the leaf augmentation is the emission time.
It falls back to the message creation time when the envelope omits
`emitted_lt`. The scan does not read the creation field of the message
or require equality of these two times.
Queue order comes from the dictionary, including the 96 routing bits.

Given a bidirectional certificate and equal root indices, the ordered
leaf result agrees across physical layouts. With the same block catalog
and label table, loading fails on both sides or succeeds with related
sources. The lookup slots may differ. This derives the queue lookup
correspondence used by Project. For aligned lists, a successful first
load and snapshot yield the same snapshot on the other side. Inserting
that read immediately after the first preserves the scan result.

This projection assumes well-formed ordinary states and regular
intermediate addresses. The fee reader accepts envelope tags 4 and 5
and leaves version two metadata uninterpreted. It does not validate the
rest of the queue information or recompute internal augmentation.
Labels are external. The first matching entry for each full key must
identify the message and envelope throughout the paired reads. A
changed envelope for the same key requires a new check of that premise.
The proof makes no claim about write durability or delivery deadlines.

## Full shard positions

[StatePosition](check/recovery/StatePosition.lean) distinguishes two
ways to read the same ordinary unsplit state header. Both require a
zero prefix length and the other header checks in Project. The strict
identifier reader accepts only a zero prefix value. Its result equals
Project.position. The state reader also accepts the 64-bit value with
only the top bit set. The lower 63 bits must be zero. That bit belongs
to the prefix value, separate from the preceding constructor and length.

This models the common full-shard state case for workchain zero and
the masterchain. It preserves strict successes and characterizes the
only extra prefix admitted by the state route. The distinction applies
at any height. The reader does not validate arbitrary shard identifiers
or the rest of the state.

Each position can be paired with the ordered leaves read from the
first reference by Pending. A successful strict observation has the
same state observation. Both routes preserve success and failure
under a bidirectional layout certificate. Reading a genesis queue does
not create a payment ticket. The positive-height rule and the strict
header checks in the existing snapshot projection remain unchanged.

## Applied successors and session writes

[AppliedPath](check/recovery/AppliedPath.lean) starts from a known block
in an immutable snapshot. It follows a stored successor only if that
successor is applied. A successful bounded walk gives the unique maximal
path. A missing link or an unapplied target ends the path. Exhausting the
bound while an applied successor remains returns no result. The bound
controls the model's recursion. A completed recovery checkpoint emits no
more chain effects for later attempts.

[SessionWrite](check/recovery/SessionWrite.lean) checks consecutive write
numbers and a fixed key and value. After any nonempty accepted log, the
table contains the value at that key and preserves every other entry.
The first write can insert a missing entry or replace a different value.
The whole table stays unchanged exactly when it already held that value.
Every write still advances the sequence number.

The restart theorem starts with an accepted log of one write per
successor. It derives the stable value for later walks of the same path.
In the example six successors take sequence 1 to 7 and two further
walks take it to 19. These are conditional model results. They assume
a successful traversal and a fixed metadata write per successor. The
examples omit rotation, other concurrent writes and changes in session
membership. The models do not establish that every node takes this path,
that all native logs satisfy the check or that storage survives arbitrary
interruptions.

### Validator fee pools across a replay cut

[FeePool.lean](check/recovery/FeePool.lean) derives the fee balance for
every successful native-currency ValueFlow replay. It separates rewards,
imports, ordered transaction fees, inward fees and recovered funds. At
any cut, the exact intermediate point closes the first balance and opens
the second. The model retains the existing per-block width checks.

For two chains the caller must supply a separate reconciliation. The
initial outstanding amount plus the final shard pool must equal the
final outstanding amount plus the initial shard pool and master imports.
The proof keeps both endpoints in the equation so delayed imports do
not disappear through truncated subtraction. It does not establish the
reconciliation from network delivery or inclusion history.

### Delayed imports of validator fees

[ImportBatches.lean](check/recovery/ImportBatches.lean) consumes the
ordered prefix of shard entries covered by each master tip. The amount
must equal the fees of the newly covered rows. A repeated tip can import
zero. Stopping early leaves a suffix for a later replay.

The outstanding balance theorem retains shard recoveries. With zero
shard recovery and successful replays on both chains, the joint theorem
derives the carry condition of the fee pool model for an initially empty
backlog. The suffix supplies the closing backlog. A successful full
inclusion scan and a successful batch scan leave no rows outstanding.

The batch check alone does not authenticate tips or enforce their order.
It takes the supplied shard sequence and heights as inputs. It does not
model shard splits or merges.

### Undelivered parcels and pending fee imports

[TransitBalance.lean](check/recovery/TransitBalance.lean) combines both
chain replays with the imported prefix and the remaining shard fees.
The balance includes the value and remaining forwarding fee of each
undelivered parcel. Omitting pending imports preserves it exactly when
the uncovered suffix has zero gross fees.

The amount-level result takes an aggregate transit equation. The parcel
result derives that equation from checked queue deltas and a permutation
matching opening parcels and sends to closing parcels and deliveries.
It keeps shard imports and recoveries explicit. The matching premise
concerns deliveries, independent of later physical queue removal.
It does not prove message provenance or authenticate the supplied tips.

### Delivered parcels awaiting cleanup

[QueueCleanup.lean](check/recovery/QueueCleanup.lean) counts parcels by
their full identity, including the envelope and remaining fee. It follows
two linked sequences of checked physical queue updates. At each endpoint
the caller partitions the two queues into undelivered parcels and delivered
parcels still awaiting removal.

Under these conditions, matching the opening stale parcels and deliveries
to removals and closing stale parcels is equivalent to the transit matching
condition. The corrected balance keeps stale amounts at both endpoints,
so removing a previously delivered parcel creates no new export. The
partitions and their correspondence to actual delivery records still
require external evidence. No cleanup deadline is assumed.

### Classifying delivered parcels from events

[DeliveryOrder.lean](check/recovery/DeliveryOrder.lean) starts with two
empty queues and linked, checked updates. At a cut it checks unique send
keys, unique deliveries, a matching send for every delivery and a matching
delivery for every removal. Matching uses the complete parcel. Filtering
the final queues by the delivered set then supplies the stale amount in
the corrected balance. This derives the closing partition and cleanup
condition used by QueueCleanup.

The cut check alone says nothing about the order of earlier events.
For a supplied chronological interleaving, everyCut tests all prefixes
through each block boundary. It does not recover ordering within a block
or prove the authenticity of the event stream.

### Resuming with deliveries pending cleanup

[DeliveryWindow.lean](check/recovery/DeliveryWindow.lean) takes two cuts
of a chronological history audited from empty queues. At each cut, the
sent parcels must match the physical queues plus removals. Subtracting
the earlier cleanup equation gives the interval equation, including
deliveries still queued at the opening cut. This works for empty intervals
as well. Regrouping the interval by chain preserves the resulting counts.
With checked, linked updates on each chain, the live opening parcels and
new sends match the live closing parcels and deliveries in the interval.
The caller still supplies the interleaving and both physical snapshots.

### Carrying unimported fees across a replay window

[WindowLedger.lean](check/recovery/WindowLedger.lean) joins the live
parcel balance to both account replays and fee imports. The batch starts
with the unimported shard rows from the previous cut followed by the
new shard rows. Only the latter advance the shard state. The equation
counts outstanding fees at both cuts and keeps shard recovery explicit.
It assumes the supplied pending rows belong to the opening cut and the
master tips describe the correct shard history.

### Recovering the unpaid suffix from two cuts

[ImportCut.lean](check/recovery/ImportCut.lean) checks each declared
shard tip against the last newly covered row or the previous tip on a
repeat. It checks the imported amount and retains uncovered rows. A
successful scan with no remainder also passes the inclusion scan.
Given successful opening and closing scans, if every fresh shard height
exceeds all opening tips, the new master rows import exactly the batch
needed by WindowLedger from the opening suffix and fresh rows.
This checks height and block labels within supplied histories. The
initial tip, chain linkage and authenticity of those labels remain
external obligations.

### Binding tips to archive files

[ArchiveTips.lean](check/recovery/ArchiveTips.lean) pairs each master
declaration with its declared shard file hash. The archive lists an
anchor followed by one reference per shard row in order, with unique
heights. A matching declaration must agree with the stored root and
file hash at that height, including for repeated tips. The interval
proof uses an exact extension of the opening archive and preserves the
batch guarantee from ImportCut. This model assumes a single shard and
externally computed labels. It does not parse files or compute hashes.

### Checking both directions at a cut

[PairedCuts.lean](check/recovery/PairedCuts.lean) adds the master archive
and checks every shard row's reverse reference against it. The two
archives include their initial anchors and must retain the earlier
prefixes across the interval. Successful shard walks before and during
the interval imply that each fresh height exceeds every opening shard
tip. The interval theorem therefore requires no separate height bound.
These checks establish reference membership within the two supplied
prefixes. They do not establish a causal order for arbitrary input
graphs, authenticate file labels or cover changes in shard topology.

### Requiring an order for cross-chain references

[CausalCuts.lean](check/recovery/CausalCuts.lean) checks a sequence of
master and shard advances from the two anchors. Each step requires the
opposite reference, including its file hash, in the prefix available at
that step. Archive positions start at the anchor even when block heights
start above zero. A successful schedule consumes both lists exactly.
A cut admits such a schedule precisely when it passes PairedCuts and
there is an interleaving respecting the declared references. If neither
next dependency is available and rows remain, no continuation exists.
The witness describes a possible order. It does not recover actual
arrival times, check within-block events or authenticate archive labels.

### Comparing observations at batch boundaries

[BatchEndpoints.lean](check/recovery/BatchEndpoints.lean) consumes the
next row from the indicated chain, checking the opening point, ordered
queue and QueueValue conditions. Each update reads only its own chain.
For fixed row lists a complete interleaving returns exactly the product
of the separate replays, including failure if either replay fails.
When the entries match a successful CausalCuts scan, switching to its
order preserves the two final points and queues or the same rejection.
The original order need only consume both lists exactly. It may fail
the causal check. This result does not equate intermediate observations,
cross-chain reads, notifications or storage effects in a running node.

### Recovering a position from applied state

[ResumePosition.lean](check/recovery/ResumePosition.lean) derives a
candidate prefix length from the local applied height relative to the
anchor. It replays that prefix and compares the entire point and ordered
queue. It returns a suffix exactly when replaying the complementary
prefix gives the supplied state. For two chains, a continuation consuming
both recovered suffixes produces the same endpoint or rejection as a
complete replay under the chain-local model.

The caller must supply the actual applied states and the original row
lists. An older valid checkpoint can also pass. The checker cannot infer
the latest durable checkpoint from a client cursor, establish atomic
writes or decide whether external notifications should be repeated.

### Locating the applied prefix from markers

[AppliedPrefix.lean](check/recovery/AppliedPrefix.lean) takes one applied
bit for the anchor and one for every candidate in chain order. The
anchor and a contiguous prefix must be marked, with all remaining bits
clear. It replays the marked rows and returns their endpoint and the
remaining rows. A successful recovery identifies the endpoint height
relative to the anchor and supplies the ResumePosition check for each
chain. Completing both suffixes preserves the chain-local result.

The reader must bind the bits to a complete ordered candidate list
from a consistent snapshot and compare the reconstructed state to the
database. A stale but internally consistent snapshot can pass. The
checker does not select among forks or infer publication progress.

### Cross-checking the independently read state

[SnapshotCheck.lean](check/recovery/SnapshotCheck.lean) compares the
reconstructed endpoint with the supplied point and ordered queue. For
fixed rows and anchor, only one marker vector can pass for a particular
observation. Changing any bits while holding that observation fixed
therefore fails. Two accepted observations in height order are connected
by replaying exactly the intervening rows, leaving the later suffix.
The read must bind the observation to the intended snapshot. Replacing
both inputs with an older consistent pair can still pass.

### Checking progress against a retained observation

[ReplayProgress.lean](check/recovery/ReplayProgress.lean) takes a
separately retained height and state root as a lower bound. It replays
from the anchor to that height and checks both fields before accepting
a confirmed snapshot at or above the bound. The intervening rows must
replay from the observed point to the snapshot. At equal height the
roots must agree. A snapshot below the observation fails even when
its flags and state agree with one another.

This check assumes a trusted observation on the same fixed history.
An observed response alone does not guarantee durable storage. Failure
can indicate that more replay is needed. A stale observation cannot
rule out later progress, and replacing both sources can go undetected.

### Checking multiple retained observations

[ObservationLog.lean](check/recovery/ObservationLog.lean) requires a
nonempty list from one chain. It checks each height and root against
the same anchored history and confirms the snapshot once. A match at
the greatest height cannot mask a conflicting earlier root. The result
is equivalent to requiring each individual check to return the same
suffix. Reordering or duplicating records preserves acceptance.

This specification replays a prefix per record. It does not establish
that the list is complete, authentic or durable. In particular, removing
all newer observations may allow an older snapshot to pass.
