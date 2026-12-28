# Round 7 · Block execution and state publication

## Domain and evidence

This is offline execution of unsigned block contexts under the pinned
REL-02 protocol configurations. No validator network or wallets are needed.
The input commits to the block bytes (including time, logical times, order
and randomness), predecessor state and any masterchain block and state
used to obtain the configuration. Do not permute a block's transactions
or reuse a different configuration. Split and merge are out of scope.

The [native collector](check/block/native.py) checks the manifest and the
complete serialized input stream. It runs both clients in block mode.
The C++ harness and Rust block_conformance apply the supplied Merkle
update and reexecute transactions. The harnesses compare transaction and
account hashes against the applied state. The collector requires their
full effects to agree, and compares each accepted block root, post-state
root and ordered transaction and account hashes with the corpus manifest.
For negative fixtures the entire outcome and reason must match.
The [refusal replay](RECOVERY.md#refusal-order-from-projected-fields)
derives the seven observed classes from selected fields and accepted
control transactions before comparing the reasons with both engines.

The original transaction cell authenticated by each matching hash
supplies fees, exit code, abort flag and ordered message references. Read
the original message cells directly. Reserializing a decoded message may
change its representation. The collector checks the manifest's logical
time, account, exit, abort and output hashes and the previous account,
transaction and logical time when the same account changes twice.
The native effects commit to those fields through transaction hashes.
They do not independently export separate fee or message columns.

| Evidence | Count |
|---|---:|
| Accepted blocks including 144 empty blocks | 366 |
| Rejections in seven native classes | 26 |
| Transactions including six aborts and six bounced inputs | 576 |
| Ordered output messages | 112 |
| Intra-block same-account dependencies | 79 |
| Additional model-only broken-link cases | 3 |

## Model

The [Lean specification](check/block/Block.lean) and
[Rattle driver](block_replay/src/main.rt) consume authenticated receipt
projections. Each distinct 256-bit value gets a unique nonzero label.
Initial account membership and the candidate post-root come from the
native boundary. Repeated writes must match the prior account root and
transaction hash and increase logical time. The model retains the gas
and other total fees of an aborted transaction. A broken link rejects
the whole block. The final publication carries no tentative fees or
messages on rejection. With no decodable pre-root in a negative fixture,
zero denotes no publication. Reasons 1 through 7 are supplied by the
native validation boundary. Code 8 denotes a modeled dependency error.

Lean proves rollback, rejection persistence, update consistency, rejection
of broken links and exact fee summation and output concatenation for
arbitrary finite accepted lists. AnTT checks the Rattle link, charge and
publish functions. The runner limits fields to u64, with a u128 fee
accumulator below 2^120 before each charge. The tests compare receipt
order, inbound references and ordered transaction outputs, as well
as the atomic publication. The root is an opaque authenticated value.
Neither model executes TVM, derives the Merkle update, proves correctness
of the queue import policy or derives every native reason from raw bytes.
[Round 14](RECOVERY.md#state-update-bytes-and-roots) separately checks
the serialized update, its child observations and the published root.
It also [checks prior logical times and message causality](RECOVERY.md#account-continuity-and-message-order)
across the authenticated transaction cells and verifies [block value and validator fees](RECOVERY.md#block-value-and-validator-fees).
The [six aborted transactions](RECOVERY.md#failed-transfers-and-terminal-refunds)
link back to their original senders through terminal refunds.
[Account paths](RECOVERY.md#account-paths-and-balances) link all 576 postings
to their opening and closing dictionary entries. [Settlement](RECOVERY.md#settlement-of-closed-blocks)
reconciles those paths with the aggregate balances and internal message
values in each block. [Unaffected account lookups](RECOVERY.md#unaffected-account-lookups)
are checked against the paired compressed dictionary paths. A separate
[state table](RECOVERY.md#state-roots-from-child-observations) connects
ordinary records and pruned observations to the published root.
[Tree reconstruction](RECOVERY.md#rebuilding-the-post-state-tree)
checks replacements from the previous state and all 319 consecutive
state links. The [recovery trace](RECOVERY.md#restarting-the-reconstructed-tree)
reconstructs this tree when the durable block and claim cursors reopen.
Equivalence of the full production transition remains M3.

## Old messages in two consecutive admission phases

The [intake model](check/block/Intake.lean) studies how an old queue can
be split between blocks. The native replay above fixes the block before
execution. Its 366 accepted blocks do not measure the scheduling choices
below. The intake proofs run without private block data.

The example starts at the third block of a two-sender history. Ten
transactions can be outstanding and the normal logical time limit is ten
ticks. Five of the first ten jobs go to other accounts. All other jobs
in the 28-element queue go to one shared recipient, served in order.
The other accounts stay below the limit. An outgoing payment joins the
tail before the next block. The final shared job triggers a withdrawal.
Refusal of the payment produces a return. Each creates one message.

At each wait that can affect admission, the caller has submitted ten
jobs plus one per prior wait. A [service step](check/block/Intake.lean)
requires the visible shared publications to cover the shared responses
already consumed and to fit in the submitted prefix. The peak is the
maximum of the shared finish offset and the remaining accounts' offsets.
The shared offset starts at one and increases by one per job, plus one
for the terminal trigger. This assumes no earlier gas, size or timeout
stop. The visibility conditions are hypotheses about the caller's load.
A worker log can precede publication and a commit log can precede the
load. The same marker sequence can therefore give 14 or 15 admissions.

Let a and b count old messages admitted in blocks three and four.
The proof bounds a from 14 through 23 and b from min(10, 29−a)
through 29−a. All 25 pairs have witnesses in the count model. A count
witness does not establish a possible thread execution on a node.

The final waves are explicit assumptions of the example. Old messages
precede new waves. When both triggers run together, the new pool
transactions start after the later trigger finishes. If a+b equals 27,
the emitted times coincide and the return must have the smaller queue
key. If a+b equals 28, only the withdrawal is already queued and it
runs first. Otherwise the return runs first. At a of 21 or more the two
pool transactions fit into block four and only their payout waits for
block five. For smaller a the fifth intake is max(2, 29−a−b).

The example applies the existing Transfer.Rules gas and message prices
with the following v17 inputs. No VM cost is inferred from a block hash.

| First pool input | Return gas units | Withdrawal gas units | Gas and forwarding total |
|---|---:|---:|---:|
| Return | 168244 | 1061953 | 9086922 |
| Withdrawal | 167387 | 1062785 | 9086756 |

The withdrawal output costs 885601 to forward for 13 charged cells and
10984 bits, excluding its root. The return has no output. The 166 difference
is conditional on these measurements. The receipt theorem checks two
consecutive receipts projected onto the pool account using the scheduled
logical times, an accepted prefix and matching account and transaction
links. Publication adds the original receipt fees and ordered outputs.
It keeps the modeled gas and full forwarding cost separate. A stale link
or non-increasing time rolls back publication. The caller supplies the
receipt identities and the mapping of roles to these two transactions.
The proof does not reconstruct them from native cells or prove the
collator's memory ordering.

### From trigger times to paid fees

`Block.Intake.Native.classify` derives equal trigger times exactly when
a+b equals 27. At equality it assumes the return has the smaller key.
`Native.accepted` checks the two input identities against the order from
the times and keys. It requires the observed bounce roles, gas units,
output measurements and receipt links. Under those assumptions the
published fees plus the carried fees are 9086756 when a+b equals 28 and
9086922 otherwise. The two receipts include the collected share of the
forwarding fee. Only the remaining share travels with the message.

`Gate.deterministic` uses an explicit ordering hypothesis. Reads before
the ninth publication see less than nine, and the deciding read sees
nine after that publication and before the tenth. Given valid previous
reads and space below the queue cap, the exact intake then depends on
the number of earlier reads. `Gate.width` specializes this to 20–23
messages. This models an ordered observation window. It does not infer
atomic visibility from timestamps or log order.

In a separate controlled replay, 68 histories exercised all 25 pairs.
Eight had equal trigger times. Sixteen ran the withdrawal first.
The 14-message boundary used timed waits and has no corresponding
synchronization guarantee. These observations are outside the public
proof inventory.

### Fourteen-message boundary

A separate replay replaced the timed observations above with six
controlled histories. Each had nine shared jobs and five other jobs
issued before the deciding read. The worker published its ninth result
and responded before returning to the scheduler. A callback on that
same worker then signaled the caller through a mutex. The replay used
no delay to authorize the read. Each of two runs covered all 25 intake
pairs using the replacement histories and 19 other histories.

`Block.Intake.Park.decision` assumes this successful ordering, visibility
of the ninth publication, the issuance bound and the earlier read bounds
5, 6, 7 and 8. It derives intake 14 and a stable peak of ten when later
contributions stay at most ten. `markerAlone` shows why a log message
before publication is insufficient. The theorem does not formalize
Tokio scheduling, guarantee a worker parks, or prove Rust memory semantics.

## Reproduce

Use the [toolchain](README.md#reproduce) and clean FEE_TOS and FEE_RTOS
checkouts and TRANSFER_CLI from [the pool replay](POOL.md#reproduce).
Keep the REL-02 corpus in that checkout. Build the matching exporter
in the same CMake configuration as conformance-ref-cli. Build the Rust
example with the pinned workspace lockfile on the evidence host.

```bash
ninja -C "$TOS_BUILD" conformance-block-export
(cd "$FEE_RTOS" && cargo build --release --locked -p rtos_executor --example block_conformance)
export BLOCK_EXPORT="$TOS_BUILD/test/conformance/conformance-block-export"
export BLOCK_RUST="$CARGO_TARGET_DIR/release/examples/block_conformance"
export BLOCK_LOG="$(mktemp -d)/block"
check/antt.sh blocks
bazel build --define checked=off //blocks //block_replay
check/blocks-negative.sh
python3 check/round7.py --main
```

The transfer binary, exporter and Rust executable must match the
[reviewed digests](check/round7.py). BLOCK_LOG must be a new directory.
Keep the effects, labels and ordered inputs there. The full CI requires
both native tools. Without them the general local suite reports a skip.
The check follows the [native revision review](CI.md#reviewed-native-revisions).

## Masterchain fee burning

[BurnFlow](check/block/BurnFlow.lean) models one currency, a present
burning configuration and zero initial collected and burned balances.
There are no blackhole credits. All coin fields have 120 bits. The fee
calculation widens to 128 bits with 32-bit configuration fields.

The imported portion burns a fraction of the shard fees after subtracting
the shard creation fees. The local portion rounds once on the sum of
transaction and incoming message fees. The current block reward is separate.
The builder deducts the imported burn before adding local fees. The
validator adds gross amounts before subtracting both burns.

For a positive denominator, numerator at most 256 and fraction at most
one half, Flow.net proves equal burned and collected amounts and their
conservation when the shard subtraction succeeds and all four gross
inputs together fit in 120 bits. Flow.netRefusal covers an invalid
shard subtraction. Flow.fixture checks the one-half configuration on
116-bit inputs before adding the current block reward. Flow.agreement
uses a weaker bound for that earlier stage.

The proof is about arithmetic projections. A valid configuration alone
does not establish the numeric premises. The models assume consistent
inputs from the two paths and omit other currencies and block checks.

## Blackhole credits

[Blackhole](check/block/Blackhole.lean) adds a finite list of amounts
destroyed by successful transactions to the preceding fee model.
The builder accumulates them between the imported and local fee burns.
The validator maintains a separate accumulator and adds it to the fee
burns at the end. It may visit the same amounts in a different order.

Under the fee model's bounds and successful shard subtraction, if total
destruction fits in 120 bits, every prefix fits and both orders produce
the same result. Total destruction plus collected fees equals gross fees
including the block reward plus the blackhole credits. These credits
do not reduce collected fees again. Empty lists recover the fee-only
projections. Invalid shard subtraction remains a refusal.

The permutation, initial zero balances and successful processing of the
credits are assumptions. The proof does not establish credit origin,
scheduling, lock success or complete block validation.

## Inbound blackhole amounts

[BurnSource](check/block/BurnSource.lean) links ordinary internal
messages to the credit list used by Blackhole. Before version 12 the
extra field contributes an IHR fee and the combined amount must fit
in 120 bits. Starting at version 12 the extra field is a flag value
from 0 through 3 and leaves the amount unchanged.

For a fresh transaction on the masterchain, a nonzero prepared amount
moves to the burn field when the configured address matches all 256
destination bits. Other messages keep the prepared amount available.
The two fields sum to the prepared amount for each admitted message
and over any finite list. The block theorem assumes that the validator
observes a permutation of the same messages, subject to the same
fee configuration and representability bounds as Blackhole.

The projection starts with decoded messages, a resolved destination
and a single currency. It omits anycast rewriting, other transaction
admission checks and subsequent execution and commit.

## Ordinary transaction fee handoff

[BurnSettlement](check/block/BurnSettlement.lean) checks a finite sequence
of ordinary internal transactions for one masterchain account from
version 12 onward. Each receipt carries the post-transaction balance,
exported amount including remaining forwarding fees, transaction fee and
observed blackhole amount. The projection compares the last field with
the inbound model, checks both sides of the balance equation fit in 120
bits and passes the resulting balance to the next transaction.
A rejected prefix stays rejected.

The transaction fees in that sequence supply the block fee input.
Both visits use distinct keys covering the same entries of a shared
receipt catalog. The validator may visit credits in a different order.
Under the fee and burn bounds, the final account balance plus exports,
collected fees and all burns equals the starting balance plus inbound
values, imported shard fees, the block reward and incoming message fees.

This projection assumes the account supplies all transaction fees and
blackhole amounts. Export totals and post-balances are inputs. It does
not derive the catalog, transaction results or execution order from
native storage, or establish rollback of attempted native updates.

## Account interleaving

[BurnAccounts](check/block/BurnAccounts.lean) groups ordinary receipts by
masterchain account and logical time. Each account appears once and
lists strictly increasing times. Each visit must use only listed
accounts and match their complete local sequences. These checks imply
that the composite keys are unique and that the visits are permutations.
Different accounts may use the same logical time.

Transaction fees sum first within each account and then across accounts.
Both visits have the same sum. Given successful bounded settlements
for every account, the block conserves the combined balances under the
fee and burn bounds of the single-account model. The shared catalog
supplies all transaction fees and blackhole amounts. This projection
does not check native time intervals, state links, dictionary encoding
or transfers between accounts.

## Transaction links

[BurnLinks](check/block/BurnLinks.lean) connects account transaction
prechecks to the account interleaving theorem. The projection follows
467db5f9 in `rtos/src/validator/validate_query.rs` at lines 3261–3325,
3330–3333, 3418–3421 and 3440–3460. These portions agree with 60298de3
at lines 2644–2708, 2713–2716, 2799–2802 and 2821–2841.

Each nonempty account starts from the prior logical time with a span
of one. A successful step checks the account, key, block clock,
predecessor time and label, and input state label. It consumes one
logical time unit plus the outgoing message count. The start of the
block is excluded and an interval may end exactly at the block end.
For any two consecutive rows, the latter starts at or after the first
interval ends and carries its transaction and output state labels.
The final state label is checked even when the new account is absent.
A present new account also has to match the last transaction.

For distinct owners, these checks imply the ordering premise of
`Accounts.block`. The two visits, per-account receipt conditions and
fee bounds remain explicit. Rows and receipts share a key. Their
origin from the same decoded transaction is assumed. Labels are
opaque equality tokens. The two addition bounds delimit the
non-overflowing domain. The model assumes decoded field widths,
successful message and state decoding, and the supplied dictionary
iteration. It omits outgoing message numbering, storage and error
diagnostics. The seven reports concern this projection.

## Decoded transaction projections

[BurnTransactions](check/block/BurnTransactions.lean) derives both
the time and state row and the monetary receipt from a single record
per key. The record includes a decoded internal input, the total fee,
the outgoing count and internal messages paired with their envelope
fees. The export sum uses each message value plus its remaining
forwarding fee. The count must fit 15 bits and equal the list length.
A stable map supplies balances for opaque account state labels.
The execution burn is reconstructed from the inbound message.

Given the transaction links, per-record economic checks and matching
boundary balances, the account run reaches its declared final balance.
The block theorem uses this result for both visits, retaining the
visit checks and fee bounds. The seven reports do not assume two
independent row and receipt tables or prior success of an account run.

The projection follows 467db5f9 in `block/src/transactions.rs`
at lines 1600–1650 and 1835–1842 and
`rtos/src/validator/validate_query.rs` at lines 6016, 6091–6092
and 6528–6534. These sections match 60298de3 at the same
transaction lines and validator lines 5093, 5168–5169 and 5640–5646.
The serialized transaction omits the execution burn. The theorem
assumes successful decoding, a complete listing of the associated
envelopes, a consistent state balance map and the externally supplied
labels. It covers single-currency internal transfers under the
existing version and amount conditions. It leaves native decoding,
envelope lookup and the rest of execution outside the proof.

## One message in transit

[Transit](check/block/Transit.lean) links decoded internal transactions
between two distinct masterchain accounts. A delivery consumes the one
pending envelope and produces at most one new envelope to the other
account. The old state label must equal the current label for that account.
The other account retains its state. The check reuses the decoded balance
equation and the reconstructed burn. The supplied envelope includes an
opaque message identifier, both addresses, value, creation time, forwarding
fee ceiling, remaining fee and bounce flags.

An intermediate routing step keeps all message fields except the remaining
fee. It charges exactly the reduction in that fee. A final import takes
the entire remaining fee as routing income. Only the message value enters
the transaction balance equation. Across every accepted finite sequence,
the sum of both balances, pending value and remaining fee, transaction
fees, routing fees and burned value stays constant.

For two consecutive deliveries separated by a routing step, the accounts
alternate. If the second transaction returns a marked bounce and a third
receives it after another routing step, the third starts from the first
transaction's ending state. The model checks reversed addresses and flags.
It takes the decoded message association, balance lookup and transaction
results as inputs. It does not derive a bounce from VM failure, price a
route, validate a physical route, or establish eventual delivery.

## Return after a failed internal transaction

[ReturnPhase](check/block/ReturnPhase.lean) takes ordinary internal inputs
from version 14 onward. A skipped or failed compute phase requests a return.
After successful computation, the action phase must fail and request one.
The input must also allow a bounce. A requested return can be funded exactly
when the inbound value covers the capped action fine, gas and full forwarding
quote. A fine above that value prevents even a free return.

The local share is the full quote times the 16-bit first fraction, divided
by 65,536 with downward rounding. A funded reply reverses the addresses,
sets the bounced flag and clears the bounce flag. The message carries the
remaining fee. Its value excludes the fine, gas and full quote. The transaction
receives the fine, gas and local share. Under the stated original balance,
width, single-envelope and address checks, the constructed delivery passes
the existing transaction check and preserves the path total. If it is
forwarded and delivered, the original sender resumes from its post-send
state and receives the computed message value as its input.

For a single pending envelope initially within its fee ceiling,
`ReturnPhase.forwardIff` accepts any finite sequence of charge and remainder
pairs exactly when each pair adds up to the previous remainder. After
a generated return and successful delivery, `refundTrace` binds the entire
refund envelope except its updated remainder. The local share, intermediate
charges and final collection sum to the full quote. The model takes the
route and individual charges as inputs and does not select network paths.

`routedRoundTrip` links the original send, any finite outbound route,
a funded return, any finite inbound route and final receipt. Each accepted
route reduces to a single hop with the same final state and no truncation
of its accumulated charge to 120 bits. Empty routes are included. The
result binds both envelope identities, resumes the sender at its post-send
state, and accounts separately for routing fees, transaction fees and the
total held across both accounts, in-flight value and fee pools.

The model assumes no rent, blackhole burn, other deductions or earlier
outbound messages. Phase results, available action funds, price quote,
labels and state balances are supplied. The record projects only the
fields needed by the transit checks. This result does not execute a VM,
derive message size or prove physical delivery. Disabled and underfunded
returns specify no outgoing reply and leave other transaction effects open.

## Block replay arguments and output

[BlockCommand](check/block/BlockCommand.lean) models
[block_replay.main](block_replay/src/main.rt) and the three
[block helpers](blocks/src/lib.rt). The history scan keeps the last
matching account. A broken link sets code 8 when the accumulated code
is zero. A nonzero code prevents further state updates, while the driver
continues printing transaction and output rows. The completion line uses
the old root and zeroes the paid amount and message counters on rollback.

The text model accepts unsigned ASCII decimal tokens with optional plus
and leading zeroes. It stops scanning at the first invalid or out-of-range
token. The complete-command theorem allows an arbitrary ignored suffix.
It covers any uniform choice of plus and zero padding on the input
words and returns the exact decimal rows with spaces and newlines.
Malformed transaction headers preserve previous rows. If an output
identifier is missing, the current header already includes the declared
size and only available identifiers appear. The success flag describes
command completion, independently of the block result code.

The command proofs use representable input words and total fees below
2^120. Comparison with the native program additionally needs representable
running message counts, including the declared size of a partial record.
Identifiers are opaque numbers. Process diagnostics, resource exhaustion,
compiler behavior and the correspondence of the hand-modeled control
flow to native execution remain outside the Lean proof.

## Delivery to the sending account

[SelfRoute](check/block/SelfRoute.lean) adds eight proofs for one ordinary
masterchain account with at most one outstanding internal message. The
two-account `Transit.deliver` rule still requires distinct addresses. Here
the false slot supplies the only account cursor. A send debits the message,
remaining forwarding fee and local fee from that balance. Each delivery
requires the current cursor, the same owner at both endpoints, the exact
pending envelope, matching outgoing amounts and a checked transaction.
The original hop rule splits the remaining forwarding fee.

The proofs relate the failed delivery to `ReturnPhase.build` given restored
balance, sufficient value and the version, timing and message conditions.
When a returned message settles, the final credit starts from the failed
delivery's post-state even if its balance equals another snapshot's.
Any accepted finite path conserves the one account balance plus pending
value and fees, transaction fees, routing charges and recorded burn.

This is an economic projection. The initial send requires the observed
debit equation. Snapshots, prices, phase outcomes and message identifiers
are supplied. The proofs do not derive VM execution, account history
links, queue ordering, native serialization or final account persistence.

## Insufficient balance and another self-send

[Retry](check/block/Retry.lean) checks an ordinary same-owner envelope
with no outstanding message, a creation time one tick after the local
time, no bounced flag and remaining fees within the ceiling. For a single
mode-1 action with other eligibility checks supplied, no ignore-errors bit
and no fine, the projection reports 37 exactly on a strict shortfall and
keeps the pre-action state. Equality can cover the charge if the supplied
post-debit balance is zero. Inconsistent snapshots and ineligible attempts
yield no result. A separate successful send followed by final credit must
use that send's envelope and post-debit cursor. The proofs track both
transaction fees, the forwarding remainder and conserved funds.

[RetryTrace](check/block/RetryTrace.lean) allows finite sequences of the
existing SelfRoute events interleaved with recorded shortfalls. Checking
succeeds precisely when the original path with those records erased
succeeds and each shortfall is valid at the state reached by its prefix.
The proofs preserve funds and compose checks across any split. This
extends the economic projection above. A repeated attempt is a new
action. VM execution, effects outside the projected state, persistent
recovery and native action-list rollback remain outside these claims.

## Interleaved self-transfers

[LaneQueue](check/block/LaneQueue.lean) models independent account histories
interleaved through a single FIFO queue. A lane is the position of a balance
in a list. Sending and receiving use the same position. Message equality
includes that position, the supplied byte list, the amount and the remaining
forwarding fee. Equal bytes can occur in different lanes. Reissuing a message
after receipt is allowed.

An accepted step checks the supplied final balance by addition over natural
numbers. Failed attempts and sends can receive external credit. A send
locks the amount and remaining forwarding fee in the queue. A receipt must
match the head, credits the amount and adds the remaining fee to the fee
ledger alongside the transaction charge. The path theorem tracks balances,
locked amounts and fees through any successful finite run. The FIFO theorem
equates the initial queue followed by all emissions with all receipts followed
by the final queue, preserving order and repetitions. It also sums the charges.
Empty endpoints give equality of the two message lists. A cut carries the
whole intermediate state, including pending messages.

The earlier single-envelope proofs check self-send eligibility and retry
conditions. This separate model takes event classification, fee amounts,
message fields, funding and scheduling as inputs. It does not establish a
production schedule, byte decoding, fee distribution to validators, global
message uniqueness, durable recovery or transfers between distinct addresses.

## Queue acceptance and receipt identity

[QueueAcceptance](check/block/QueueAcceptance.lean) gives three checks for
a proposed final state of [LaneQueue](check/block/LaneQueue.lean). Together
they are necessary and sufficient.

1. At every prefix the receipts must be a prefix of the initial pending
   list followed by the messages sent so far.
2. A separate pass over balances and fees must reach the proposed ledger.
   This pass ignores the queue.
3. Removing all receipts from the front of the initial list followed by
   all sends must leave exactly the proposed queue.

Comparing the two complete lists alone could accept a receipt before its
send. The prefix check rules that out. Neither an empty initial queue nor
unique messages are required for these three checks.

A separate result requires distinct supplied byte lists across the initial
queue and all sends together. With that premise, a receipt matching an
offer by bytes identifies its position in that combined list and its full
message. A consumed message and a pending one cannot then share bytes.
A successful reissue can violate this premise.

The Bridge variant takes a separate account index for each event. A send
debits its actor and leaves the distinct destination balance unchanged.
A receipt must match the queue head and name its destination as actor.
The remaining forwarding fee is locked on send and added to the fee ledger
on receipt. The trace theorem accounts for external funding, fees and
pending messages. Receipt identification carries over with the same
distinctness condition. The three-check equivalence above applies to
the original same-account model.

The models take address indexes, bytes, fees and event order as inputs.
They do not decode addresses from messages, check the funding source,
establish scheduler behavior or prove actual validator distributions.

## Half-value replies

[HalfReply](check/block/HalfReply.lean) extends the distinct-account
[queue model](#queue-acceptance-and-receipt-identity). The caller supplies
the classification as an ordinary mode-one half-value request. For a
balance b and incoming amount v, let g be the fixed charge before the
send action, l the local action fee and r the remaining forwarding fee.
Use the full pre-action charge including storage when applicable.

* Below g, the available amount b + v is outside the quote.
* At or above g but below g + floor(v / 2) + l + r, the quote gives
  code 37. The receipt consumes the head without emitting a reply.
  It leaves b + v - g on the account and charges g.
* At or above the second threshold, the reply sends floor(v / 2) and
  reserves r. The transaction fee is g + l. The original incoming route
  balance enters the fee ledger on either accepted receipt.

The priced check reads b from the recipient lane and binds the proposed
fee, final balance and optional output to this quote. It also requires
the corresponding queue operation to succeed. A plain receipt alone
does not establish that the action failed. A successful reply comprises
two adjacent accounting entries. Their intermediate balance is internal
to the calculation. It is not a transaction boundary.

If the first attempt was exactly one unit short and could pay g, a fresh
input of the same value with the same charges and no intervening balance
change passes the quote exactly when v exceeds g. It leaves v - g - 1.
This is a test of the amount available for a new send. It does not establish
arrival of a fresh input, replay an earlier message or verify the contract,
prices, destination selection or storage policy.
