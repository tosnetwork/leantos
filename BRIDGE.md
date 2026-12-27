# One threshold expression, four checked definitions

For every unsigned 64-bit total, including zero and the maximum, the
numeric threshold is the least integer q with 3q ≥ 2t. This statement
does not admit a committee or verify a certificate.

[threshold.expr](check/bridge/threshold.expr) is one fully parenthesized
term over natural numbers. [The runner](check/bridge.py) validates the
grammar and substitutes exactly those bytes into both proof templates.
The two kernels independently check definitional equality against the
actual declarations, including their rounding constant. No sampled
input or comparison of pretty-printed results establishes the equality.

* [Lean](check/bridge/Threshold.lean) imports Simplex.Quorum through
  Contract. It checks equality by reflexivity, identifies the least
  solution, checks UInt64 representation without truncation and derives
  the source theorem from the three native postconditions.
* [AnTT](check/bridge/Threshold.antt) extends the actual quorum spec in
  a temporary directory. Reflexivity ties the term to the definition
  referenced by the Rattle postcondition. Natural-number arithmetic
  proves both inequalities, the bound and uniqueness.
* [ESBMC and Kani](check/bridge_native.py) insert that same expression
  into independent harnesses, with a 128-bit operand before any product.
  Each checks equality and the least-solution conditions on a symbolic
  u64. ESBMC checks both preprocessor branches of tos/quorum.h using the
  original proof type shim. Kani loads block/src/quorum.rs via the
  production proof crate's path attribute. Each implementation is
  loop-free. The numerator is bounded by 2^65 and the divisor is 3.
  The quotient fits u64, excluding the C++ overflow throw. Rust panic
  checks and C++ unsigned overflow checks remain enabled.

## Reproduction

Use the [pinned tools](README.md#reproduce), sibling source repositories,
ESBMC 8.9.0 and Kani 0.68.0. Fetch both native main refs first.

```bash
check/toolchain.sh
python3 check/bridge.py --main
python3 check/bridge_native.py --main
```

The suite runs the two kernels by default. Set QUORUM_NATIVE=1 for the
native proofs. Distinct source revisions are checked once. In temporary
copies the harnesses replace the rounding constant 2 with 1 in each of
five definitions in turn. For t = 2 this changes the result from 2 to 1.
Require a failure of the specific equality check, then restore and prove
again. The two kernel controls omit dependent theorems to isolate the
failed equality. The regular builds include them.

## Trust boundary

This is a shared-expression proof for a restricted arithmetic fragment.
The interface assumes the same natural-number interpretation of decimal
literals, addition, multiplication and floor division by three in both
kernels. It trusts their elaborators and kernels, the template loader,
compiler front ends, verifier models and solvers, the u64 type shim and
the symbolic input primitives. Neither kernel rechecks the other's proof
object. Extending the method to effects or arbitrary programs needs
additional semantic arguments. Source proofs do not establish correctness
of an optimized release binary, its callers or its configuration.

### Native crate dependencies

Kani compiles the full proof crate when selecting a single harness.
The bridge stages the printed settlement rules, send adapter and native
field projections only when the selected revision imports them. All
inputs come from the same RTOS commit. Missing imported sources fail
the run. This staging neither runs the settlement proofs nor expands
the accepted native executable hashes.

[LLVM translation validation](OPT.md) checks the three numeric threshold implementations on both sides of an O3 pipeline.

## Function inventory

Run `python3 check/map_catalog.py --tsv > /tmp/leantos-maps.tsv` from the
repository root. The [indexer](check/map_catalog.py) scans the Rattle
sources in a clean checkout. It records the source location, qualified
name, signature, complete preconditions and result clauses. Each public
row gives the direct specification names in those clauses, the expressions
selected for comparison, the relevant Lean facts, the input projection,
the result or refusal and the command to run the corresponding check.
The [fee table](FEES.md) and the decision tables below supply the descriptions.

| Scope | Public functions | Check with the controlled toolchain |
| --- | ---: | --- |
| Quorum | 1 | `python3 check/bridge.py --main` |
| Fees | 7 | `python3 check/round3.py --main` |
| Other protocol decisions | 53 | `python3 check/decision_map.py` |
| TVM | 291 | `python3 check/vm_map.py` |
| Extension pairs | 7 | `python3 check/extensions/run.py --antt` |

All 359 functions from 15 public libraries have a decision entry.
The 16 executable sources contain 80 free functions and four Stack
methods. Each of the 84 driver entries lists its own evidence and check.
The inventory distinguishes equal names by module and receiver.
Driver rows leave the inline contract and direct specification fields
empty. Three Stack helpers and all Stack.run branches use external
[method contracts](check/compound/StackMethods.antt). The word and emit
helpers use [byte conversion fields](check/cells/ByteConversion.antt).
These six entries populate the mapped AnTT field. The relation to
the executable is a manually reviewed projection under the assumptions
of the linked theorems. A proof about a helper or a shared route does
not establish equivalence of its caller or the operation it dispatches.

The twelve entries for the commands described below use their existing
report manifests. The other 72 entries use [DriverLinks](check/bridge/DriverLinks.tsv)
for the input domain, observation, scope and qualified names, and
[DriverSites](check/bridge/DriverSites.tsv) for the Lean declarations and
axiom reports. The index checks the source pins, qualified names, line
numbers and the selected gate. For generated reports it records the
generator line. Run the listed command to check the proofs.

| Command | Entries | Coverage |
| --- | ---: | --- |
| `python3 check/ci-lean.py` | 8 | Block framing, cell helpers and commands, unit ballots |
| `python3 check/ci-lean.py --byte-antt` | 2 | cells_replay.word and cells_replay.emit |
| `python3 -IB check/extensions/run.py` | 1 | Ordered relay plans and pair receipts |
| `python3 -IB check/compound/run.py` | 4 | Accepted compound pairs, dynamic and tuple commands |
| `python3 -IB check/compound/run.py --antt` | 4 | Stack.swap, Stack.copy, Stack.drop_at and all Stack.run branches |
| `python3 check/vm_map.py` | 53 | Numeric helpers, command projections and dedicated streams |

The [byte conversion checker](check/byte_contracts.py) adds seven
[reports](check/cells/ByteConversion.lean) to the word and emit entries,
including two round trips shared between them. See the
[integer conversion checks](CELLS.md#integer-conversion-checks).
The [method checker](check/stack_contracts.py) adds the postcondition
reports for these methods to the existing entries. See the
[stack audit](check/compound/README.md) for bounds and assumptions.

The 300 references in these two tables identify 297 distinct theorems.
Four calls for selectors 2041 through 2044 share `ReplayCalls.routeExact`.
Their evidence covers guards, dispatch, charging and tagged output with
opaque result words. The operations producing those words remain outside
the claim. For `tvm_replay.main`, `ReplayStream.allTokens` compares only
the dedicated stream with explicit fuel. An unrecognized family may
return `outside`. A projected refusal need not imply a host panic.
Ordinary parsing, allocation, compilation and I/O are assumed except
where an individual proof explicitly models them.

[RestartDriver](check/bridge/RestartDriver.lean) contributes eight reports
to the clean decision passes. The gate supplies the pinned ASCII command
source and the existing recovery and action terms. The fixed loop model
renders that source and produces all 18 keys in order. Reapplying the
recovery step preserves the decision at every key. Code 3 is a normal
decision. The command reads neither arguments nor standard input.
The predicted successful exit, empty diagnostics and 80 output bytes
assume ordinary Rust loop execution, formatting and successful writes.
The proof covers the example command only. It leaves process restarts
and persistent state outside its scope.

For the six committee, vote and recovery entries, the same command
checks [eleven record expressions](check/bridge/ConsensusRecords.antt)
in AnTT and renders them into the existing Lean decisions on both
clean runs. The catalog checks six driver source pins and requires
each qualified report. The two sets of reports cover these inputs.

* [CommitteeDriver](check/bridge/CommitteeDriver.lean) has 18 reports.
  The threshold command accepts unsigned 64-bit totals. Certificate
  queries use a positive total up to 6148914691236517205. Zero members
  select the fault and delay query. Invalid signer lists produce zero
  after consuming the listed indices. The handover command uses the
  first ten unsigned 32-bit arguments, prefixes of the two fixed
  committees and the session and version pair (9, 4).
* [VoteDriver](check/bridge/VoteDriver.lean) has 22 reports. It checks
  seven ballot choices, a decimal trace read from the low digit, the
  parent mask, phase transitions and the fault loop. Fault 1 stops
  before signing and faults 2 and 3 stop before release. All other
  values run through release. Recovery covers the numeric cursor and
  the archive, queue, delivery and startup modes.

The command proofs compare two interpretations of the same argument
reader and preserve output before a rejected row. The translation of
the loops, Rust integer parsing and formatting, valid UTF-8 arguments,
allocation and successful writes remain assumptions. Identifiers are
opaque. No result establishes persistence, concurrent recovery or the
origin of committee weights.

For `payments.main`, `python3 check/decision_map.py` appends
[23 payment results](check/bridge/PaymentDriver.lean) to the generated
decision terms on both clean runs. Starting with empty history, the
driver uses both opaque key halves and the last committed phase. A
business rejection still prints a row. A short record or failed guard
stops the stream after the preceding complete rows. The proof covers
ordered numeric words, including a suffix after the declared count.
Argument parsing into unsigned 128-bit words, the translation of loops,
printing, and compilation remain assumptions. The source pin requires
review when the driver changes. The resume lemma passes an explicit
state and does not establish process persistence.

For `pool_replay.main`, the same clean decision checks append
[16 pool driver results](check/bridge/PoolDriver.lean). Two scans over
previously spent identifiers agree with membership in the model.
The driver appends successful spends while the model prepends them.
Permutation preserves membership and length without assuming equal
list order. A six-word header precedes twelve words per event. The
checks compare the sequential reader with indexed access and track the
output prefix on refusal. The model treats identifiers as opaque and
takes validity flags as inputs. The reference side adds a domain guard
to the existing oracle. Parsing, native code generation and persistence
remain outside these results.

The fee and election drivers have 29 conditional results in the main
Lean audit and share seven results about unsigned words. Run
`python3 check/ci-lean.py` with the pinned TOS sources available.
The inventory checks driver fingerprints and report names. These rows
do not add public decisions or AnTT contracts.

- [UnsignedWord](check/bridge/UnsignedWord.lean) characterizes successful
  conversion in both directions. A word contains one or more ASCII
  digits after an optional single plus sign. Leading zeroes are allowed.
  The decimal value must fit the requested width. A digit separator,
  whitespace, a bare sign or an overflowing value fails conversion.
- [FeeCommand](check/bridge/FeeCommand.lean) uses unsigned 64-bit
  words for the four fee formats. The key remains opaque. Both sides
  use the same record framing. A refused or truncated record preserves
  the preceding complete records. A budget of one step per token suffices.
- [ElectionCommand](check/bridge/ElectionCommand.lean) reads unsigned
  32-bit words from the first ten arguments. It checks bounds, ordering,
  choice and settlement after two release attempts against the
  two-candidate oracle. Even malformed tokens in the suffix are ignored.

The model starts with a list of argument strings. The translation of
native loops, host conversion routines, machine arithmetic, printing
and resource availability remain assumptions. These results do not
prove compiler correctness or account persistence.

For `transfer_replay.main`, the shared check appends three modules.
[TransferPath](check/bridge/TransferPath.lean) relates two balances,
a single pending message and collected fees to the transfer network.
[TransferOutcome](check/bridge/TransferOutcome.lean) compares the nine
numeric result fields with the transaction model.
[TransferDriver](check/bridge/TransferDriver.lean) compares the register
loop with the path reader, including completed output before rejection.
A 23-word header declares the number of 15-word events. Unused words
are ignored. A status-zero transaction keeps the previous state and
differs from a rejected command. For checked inputs and sane prices,
`commandPath` gives the output, final register relation, network path and
conservation including any value and fees still in transit.

The 65 reports concern natural-number projections. The input model
assumes parsed u128 words and a representable initial balance sum.
It trusts the source projection and tariff semantics. Arithmetic at
machine width, parsing, host resources, compiler behavior and I/O remain
outside these proofs.

The index checks coverage, source pins and proof inventories. It does
not run the proof kernels. The commands above check the selected
relations. The full suite also checks the Rattle implementations.
`direct_specs` includes conditions on inputs. `mapped_antt` describes the
selected result relation and can include inline expressions. For example,
the transfer process mapping establishes final status under its stated
projection. Its other accounting clauses require separate arguments.

The relation between the input types, choice of corresponding clauses,
and conversion of native observations to those arguments remain reviewed
assumptions. A listed decision provides no general proof of parsing,
driver composition, client equivalence or compiled binary behavior.

## Extension pair decisions

The [pair harness](check/extensions/README.md) uses the existing
conditional-expression renderer on the nine definitions in
`relay/specs/Lib.antt`. Seven Lean maps check the projections below.
The controlled run also checks definitional equality in AnTT. Rates
use the encoded cell identities supplied by the fixture adapter.

| Function | AnTT terms | Lean domain | Result |
| --- | --- | --- | --- |
| relay.arity | arity | 14 public profiles indexed by half the example number | consumed operands |
| relay.width | width | same 14 profiles | returned slots |
| relay.immediate | packed | two widths from 1 through 8 | Bridge.pack plus 17 |
| relay.price | price | tagged event and Boolean prior hit | Bridge.rate |
| relay.phase | charge | four phases with position equal to leg plus two | Bridge.four dispatch costs and markers |
| relay.advance | advance marker | budget at most 100000 and charge at most 65535 | Bridge.advance attempted fee and marker |
| relay.finish | status steps | resulting meter and budget | Bridge.finish status and step count |

## Fifty-three protocol decisions

Run `python3 check/decision_map.py` with the controlled toolchain. This
additional check runs in check/verify.sh. It needs the Rattle checkout
and the TOS source at f076bc6d. It is separate from the hosted Lean
inventory. The hosted evidence controls parse the pinned sources and check
the declaration inventory without running the two kernels. The runner pins all eleven Rattle source files so a change
to argument order, widths, preconditions or clauses requires review.

| Rattle function | AnTT | Lean target and input relation | Result |
|---|---|---|---|
| validator.vote | pair | LEANTOS.incompatible on two SlotVote values, tags 0–2 and hash equality when both carry hashes | 2 conflict, 1 duplicate, 0 compatible |
| validator.parent | parent | LEANTOS.parent with Boolean occupancy encoded as 0 or 1, evidence 0–2 and through reaching slot iff every bit in the interval is set | 0 ready, 1 wait, 2 reject |
| validator.recover | recover | LEANTOS.step at event 9, phase 0–8 | durable phase |
| validator.step | step via normal and recover | LEANTOS.step for phases 0–8 and events 0–10 | next phase or denial marker 9 |
| restart.action | action | Restart.action on the original phase, with recovered phase supplied to Rattle and the same conflict bit | action code including refusal |
| recovery.transition | next and emit | Recovery.advance and Recovery.emit on the same event | next cursor and emitted index, with the chain length for no emission |
| recovery.acknowledge | ack | Recovery.acknowledge with sent at most ready, position, message ID, published head ID and durability | new acknowledgment cursor, unchanged on mismatch, gap, empty queue or interruption |
| recovery.durable_prefix | durablePrefix | Recovery.durablePrefix with exact journal, signatures, accepted proof and state, and finalized marker | ordered prefix length 0–4 or refusal 5 for a gap |
| recovery.source_stage | sourceStage | Recovery.sourceStage for a single identity in phases 0–2 | stage a matching durable delivery before releasing its source |
| recovery.source_release | sourceRelease | Recovery.sourceRelease for a single identity in phases 0–2 | advance only from a durable delivery with matching acknowledgment and successful sync |
| recovery.repair | repair | Recovery.repair on phases 0–5 with a durable-write flag | one more stage for a committed repair of phases 1–3, unchanged otherwise |
| recovery.advance | next | Recovery.advance given immutable position, chain length, link and durability flags | progress stays fixed or increases by one |
| finality.approve | approve | Simplex.Trace.allowed for an honest voter with exact free, parent and certificate facts | authorization bit |
| handover.admit | admit | finalized and anchored with Handover.accepts on both descriptor fields | admission bit |
| handover.window | window | eligible, participating quorum and duration bound, with Handover.completes under Good | timing bit |
| certificates.add | admit | Certificates.valid after adding one ID to a valid prefix with current weight, exact membership and committee lookup | decision and updated or unchanged weight |
| certificates.enough | enough | Certificates.passes when the ID list is valid | threshold bit |
| certificates.bounds | safe, q, enough | Certificates.bounds on weight, faults and delayed weight | overlap and availability bits |
| pool.fresh | fresh | Pool.admitted with exact spend-set membership | distinct, unused pair |
| pool.payment | movePayment | Payments.edge | next phase or rejection code 5 |
| pool.route | route | Payments.edge projected to the active payout, with identity on deposit and transfer | next phase or rejection code 3 |
| pool.cash | pinned flow clause | Pool.cash given sufficient assets | unique remaining balance |
| pool.apply | allowed, delta, leaves, spend, reserve, route, shape | Pool.step given validity and fresh IDs for spend operations | decision and all five numeric state fields |
| cells.descriptor | flags and length clause | Cells.Record.wire with payload size and partial-byte flag derived from bits | both descriptor bytes |
| cells.link | link | Cells.forward | strict reference order and valid target |
| cells.complete | complete | tail from the current position | space for payload and all fixed-width references |
| cells.append_byte | encoded clause | Cells.Wide.consume after a successful prefix | next value and unread tail |
| cells.index_ok | indexOk | Cells.Frame.offsets with absolute cursor and cumulative raw offset | exact acceptance condition, emitted entry and next base |
| cells.cache_entry | cached | Cells.Cache.entry | doubled end with use bit |
| cells.cache_matches | cacheMatches | Cells.Cache.entry and the head of Cells.MarkedCache.entries given the cumulative cursor, record width and occurrence count | accepts exactly the stored u64 entry including its low bit |
| cells.root_count | rootCount | replay root list policy | one legacy root or nonempty generic list |
| cells.layout | shape | Cells.shape | special tag, bit count and arity |
| cells.child_byte | agrees | Cells.childMatches for full fields with byte-sized depth suffixes | exact comparison of all 32 bytes and two depth bytes |
| cells.metadata_slot | metadataSlot | Cells.Marked.metadataOk on an observed record with stored fields | the 34-byte slot starts at the computed offset and ends within the table |
| cells.reverse_slot | reverseSlot | Cells.Order.layer for one or two distinct indices in discovery order | indexing the reversed layer retrieves the original record |
| cells.branch_key | branchKey | Cells.Sharing.keyEq and content for a binary label and one or two binary leaf labels | equal keys identify the same label and ordered children |
| cells.chain_cut | chainCut | Cells.Chains.cutWeight for chain lengths 2–95 and 2–32 | number of A descendants emitted before B descendants from unary weight and top budget |
| cells.payload_bits | payloadBits | Cells.Payload.decode on the second descriptor and final payload byte, with zero for the empty payload | length in bits or 1024 on refusal, preserved on retained records under Cells.Reindex.Valid |
| cells.depth_step | depthStep | Cells.Depth.nextHeight, sentinel and update | zero for refusal or the longest incoming path after the edge |
| cells.stored_tag | rootTag | Cells.Stored.insertRoot | tag and surrounding compact record |
| transfer.fund | rent, least, protected | Transfer.fund using the inbound kind, actual external fee and credit | funded balance, paid rent and outstanding debt |
| transfer.fine | fine, penalty | Transfer.MsgPrices.fine with the route price, cell count and available funds | inspection charge |
| transfer.send | action, needed, penalty | Transfer.send on an observed request | status, balance, charge and total held by the new message |
| transfer.back | back | Transfer.sendBack on the balance after gas | status, balance, charge and total held by the bounced message |
| transfer.process | admit, effect | Transfer.run with prices and the observed compute step | refusal or final phase status |
| transfer.book | fees and collected clauses | Transfer.run_conserves on an accepted outcome with sane prices | fee sum and conservation including the arriving fee and collector |
| blocks.chain | chain | Block.linked given an existing predecessor and consistently interned identifiers | link bit |
| blocks.charge | direct sum | accumulated fee after a successful Block.step, both inputs below 2^120 | u128 sum |
| blocks.commit | commit twice | Block.publish using zero status as success | root and accumulated fees |
| elector.first | first | Elector.before on two stakes and timestamps | first or second |
| elector.pick | pick | Elector.choose on two effective prefix totals and floor | zero, one or two |
| elector.share | direct ratio | Elector.bonus on u32 inputs with positive total | truncated u64 reward |
| elector.release | release | mature inactive account with covered stake and paid-epoch membership | applying exit or retaining account |

All unsigned arguments are interpreted by their natural value. The Rattle
contracts for advance and transition require progress at most the u32 chain length.
The acknowledgment cursor has the same bound relative to the number of published outputs. Its position and message ID are u32. The Lean equalities hold over all naturals. Vote comparison uses arbitrary
decidable hash equality. The parent mapping assumes interval coverage
agrees and leaves construction of the bit mask and prefix to the caller.
The restart result covers the three reachable durable phases.

The runner reads the AnTT definitions as conditional expressions over
naturals and Booleans, including calls to earlier definitions. It emits
both renderings from one tree. AnTT checks definitional equality of each
rendering to the original in that module. [Lean](check/bridge/Decisions.lean)
checks the other rendering against the actual imported definitions.
Changing the shared recovery increment to two, turning the pool
reservation decrement into an increment, reversing the cell link,
comparing a cache entry with strict inequality or using 1023 for a failed
payload decode must fail both checks independently
before the original passes again. The parser, renderers and interpretation of the
primitive operations are trusted. The separate Rattle proofs establish
the implementation contracts. Storage, network delivery and production
callers are outside these equalities.

For the sum, ratio, descriptor length, byte append, metadata offset and branch key,
the runner reads the arithmetic result clause
directly from the pinned Rattle declaration. It generates the matching
AnTT definition before checking the shared term. Multiplication and
division bind more tightly than addition. The link check assumes a
previous transaction. Publication projects only the root and fees.
The release theorem checks the resulting account, including a repeated
exit on an already paid epoch. The timing result uses u32 bounds on net
and work, and requires the delay and eligible quorum assumptions of Good
for the progress conclusion. The timer test alone cannot imply progress.

For certificates, add consumes an in-range committee lookup only when
the index is valid. Its arbitrary weight argument for an invalid index
cannot make the ID admissible. The proof sums a fresh member exactly
once over the duplicate-free list of committee positions. On refusal
the prefix is unchanged. The accumulator and total weight cap is
6148914691236517205. The bounds caller must supply faults plus delay
at most the total. The Lean result encodes the first bit with weight two.
The numerical gate assumes an admitted committee and supplies no
signature or session authentication.

Pool subtraction uses natural numbers and saturates at zero. The source
pin covers the cash equation, which is stated directly in Rattle and
transcribed as the flow hypothesis in Lean. The proof uses cancellation
to fix the result. For apply, eligibility combines the event validity
flag with exact spend freshness only for operations 2 and 3. The caller
maintains the spent list and supplies those membership flags. The theorem
compares the public numeric projection, including every rejected step.
It assumes operation 1 through 6 and a stage at most 2. The Rattle width
and capacity preconditions still apply. A terminal payment maps to idle
in the active payout projection. The keyed payment history retains its
terminal state. These checks assume the validity flag and payment identity.

The cell proofs use the descriptor payload length rounded up to whole
bytes. The payload mapping also checks the completion bit on odd
descriptors and recovers the bit length from the final byte. The
bounds predicate separates the payload and reference space. The root
count predicate belongs to the replay admission policy. The underlying
generic wire decoder alone permits empty root lists. The child comparison
uses the table bounds check and fully available fields. It assumes the
observations supplied by the caller and makes no claim about how they
were computed. Stored tags here apply to the compact root only.

For transfers the input map derives the import cost, mode, credit,
observed gas charge and route price from the Lean input. The process
proof covers refused, skipped, failed, completed and single-send
computations. It compares the status projection. The component proofs
check the accounting projections separately. Send and bounce aggregate
the outgoing value and carried fee. No address, representation, or
message encoding equivalence follows. The book check extracts the two
direct equations and binds the first result as the subtotal in the
second equation. The Rattle contracts require their declared widths,
funding and fee bounds. Nothing here proves that either production
executor constructed the observations correctly.

## TVM decisions

Run `python3 check/vm_map.py` with the pinned tools. The round 12 replay
also runs this check after building Machine.lean. To list each public
TVM function's argument widths, preconditions, result type, contract
clauses and checked Lean theorem, run `python3 check/vm_map.py --inventory`.
The source digest now covers the entire TVM library. A change to its
public function inventory requires a matching change to the proof manifest.
The Lean renderer quotes the AnTT parameters `given` and `have` to
preserve these names as identifiers. The
[separate Rattle proof](tvm/src/lib.rt) establishes the implementation
contracts.

[VMMap](check/bridge/VMDecisions.lean) imports the actual [Lean
machine](check/vm/Machine.lean). The runner pins 291 Rattle
declarations and parses 304 corresponding [AnTT definitions](tvm/specs/Lib.antt).
Each expression tree supplies both renderings. The Lean proofs use
unbounded naturals for the values of the unsigned inputs. The
Rattle contract still requires its declared input widths and any
additional bounds shown below.

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.decode | charge, gate | Machine.decode with assignment, minimum version, active version, instruction length and available bits | base gas and entry bit, including disabled and truncated instructions |
| tvm.finish | status, used | Machine.finish on ADD or MUL. Supply fault 0 for success or the error from Machine.body, at most 7 | code and gas including code 14 for out of gas |
| tvm.calc | calc | Machine.body on numeric operands with the right operand on top, opcode 160 or 168 | ADD or MUL result, preserving the stack suffix |
| tvm.shape | fault, width | Machine.need and Machine.width after Machine.shuffle on a byte below 64 excluding 16 and 17. Pass class 0 for zero, otherwise 1 plus the high nibble, and the low nibble as index | depth and underflow code 2 or success |
| tvm.slot | slot, swapSlot | Machine.slot on Machine.shuffle with the same encoding and output index at most 255 | top-relative source index |
| tvm.exchange | swapSlot | Machine.slot for an exchange with arbitrary source indices | swapped or unchanged index |
| tvm.meter | spend, code | Machine.Literal.run with the same fault, base cost at most 34 and budget | status and gas, including exhaustion before or after the operation |
| tvm.operand | operand | Machine.Dynamic.operand on an unsigned tag | type error 7, range error 5 or success |
| tvm.room | enough | Machine.Dynamic.fault after operand checks with no missing argument. Exclude DEPTH. Supply the second operand on pair operations or the required extra depth 0 or 1. Both addends are below 2^30 | underflow or success |
| tvm.tuple_meter | tupleCost and the exhausted and regular clauses | Machine.Tuples.meter on a trial with zero extra charge on fault | spent gas and the original fault or code 14 |
| tvm.tuple_width | tupleWidth | Machine.Tuples.update with original length, index at most 254 and a null-value flag | length after replacement, extension or an unchanged null assignment |
| tvm.padding | padding | Machine.Literal.tiny on a nibble or Machine.Literal.signed on a byte with half-range 128 | sign-extension byte 0 or 255 |

### Arithmetic, comparisons and slice bounds

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.long_fault | longFault | Literal.signed and Literal.push with a length byte and a complete payload fitting its declared width | code 6 for a length beyond 32 extra bytes, 4 for signed overflow, 0 otherwise |
| tvm.limb | limb | Arithmetic.eval for unsigned byte multiplication, adding the existing output digit and incoming carry | full sum before splitting into the low byte and carry |
| tvm.arithmetic_fault | arithmeticFault | Arithmetic.result with fit true exactly for a present value in the signed 257-bit range | quiet result code or overflow code 4 |
| tvm.refine | refine | Comparison.sign with low parts in a common radix and a new high digit for each value | order tag 0, 1 or 2, retaining the low comparison on equal high digits |
| tvm.predicate | predicate | Comparison.eval for opcodes 25–30 with selector 1–6 and order derived from the signed inputs | predicate bit represented in Lean as −1 or 0 |
| tvm.fits_width | fitsWidth | Bits.fits with width from Bits.width and sign taken from the value | whether the signed or unsigned integer fits, including limit zero |
| tvm.size_fault | sizeFault | Bits.step for opcodes 42–43, top tag 2 or 3 and an invalid flag for NaN or a negative unsigned argument | size status, including quiet suppression |
| tvm.shift_fits | shiftFits | Shift.value for left shift with the signed input width, checked against Bits.fits 257 and the five-word zero case | exact fit bit, including rejection of zero at distance 260 or greater |
| tvm.distance_fault | distanceFault | Shift.step for opcodes 12–14, numeric left input and top tag 2 or 3 | range error 5 exactly when the distance check rejects. Arithmetic failures are independent |
| tvm.take_left | takeLeft | minimum or maximum of two integers given the signed Comparison.sign order | selected value, allowing ties |
| tvm.edge | sliceEdge | Slices.edge with the first list compared to the same-length prefix of the second | proper or ordinary prefix bit |
| tvm.empty_slice | sliceEmpty | Slices.eval on operations 0–2 with the bit-list length and reference count | emptiness of both, bits alone or references alone |
| tvm.slice_capacity | sliceCapacity | Capacity.check in ordinary mode for requested bit and reference counts | exact success bit |
| tvm.slice_fault | sliceFault | Capacity.check with the above capacity bit and quiet flag | result code, including underflow 9 or quiet suppression |
| tvm.window | windowStart, windowEnd | Windows.cut on a zero-based span for modes 0–4 and an offset at most its length | relative start and exclusive end |
| tvm.window_fits | windowFits | Windows.applyCut using both bit and reference intervals | success code on fit, exact refusal including unchanged spans and zero flag for quiet split |

### Cell reads, writes and data pushes

[VMCells](check/bridge/VMCells.lean) uses the same Machine definitions.
An input listed as a successful check may also represent quiet refusal
when that operation returns status zero.

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.prefix_width | prefixWidth | Begins.step on an immediate prefix | field shorter than the required width exactly on code 6 |
| tvm.prefix_cut | prefixCut | Begins.check returning zero with the actual prefix comparison | consumed width or zero on a quiet miss |
| tvm.ref_fault | refFault | Reads.reference on a reference index and count | code 0 or 9 |
| tvm.run_step | runStep | Reads.leading on a run of the desired bit followed by one bit | updated run length |
| tvm.load_width | loadWidth | Loads.step on an immediate byte, tag 2 | Loads.split with the decoded width |
| tvm.load_slices | loadSlices | Loads.split on fit or in quiet mode | output length in four-field slices plus the quiet flag |
| tvm.integer_limit | integerLimit | Numbers.step with opcode below 8, tag 2 and a present argument | exact Capacity.arg fault or Numbers.load on the decoded width |
| tvm.padded_width | paddedWidth | Numbers.step with opcode 16–23 and tag 2 | encoded zero-padded integer at the selected width |
| tvm.little_source | littleSource | byte-aligned field with a valid byte index and bit below 8 | bit lookup in the corresponding reversed byte slice of Numbers.little |
| tvm.cell_level | cellLevel | Metadata.level with a three-bit mask | highest level |
| tvm.depth_step | depthStep | Metadata.sliceDepth before and after prepending a child | updated depth |
| tvm.slot_step | slotStep | Metadata.rank through the earlier positions and the current mask bit | rank after this bit, capped by level |
| tvm.cold_cost | coldCost | OpenCell.run with load flag, base at most 26 and budget | status and gas from Literal.run using the projected cost |
| tvm.end_fault | endFault | OpenCell.step for 0xd1 with tag 2 | code 9 exactly for remaining data or references |
| tvm.quiet_items | quietItems | OpenCell.step for 0x3b with tag 3, success for ordinary cells | result length |
| tvm.builder_fits | builderFits | Builder.fits on current and added bits and references | exact joint capacity bit |
| tvm.builder_fault | builderFault | Builder.check on the same counts | code 8 or success including quiet refusal |
| tvm.builder_free | builderFree | Builder.step for 0x37, tag 2 with counts within capacity | available bits and references |
| tvm.builder_charge | allocate | Builder.spend on the base followed by optional allocation | cost including 500 only when reached |
| tvm.store_bits | storeBits | Store.store with room, either order and either quiet flag | resulting bit count |
| tvm.store_refs | storeRefs | Store.store with room, either order and either quiet flag | resulting reference count |
| tvm.store_alloc | storeAlloc | Store.allocation on tag 3 with the computed room bit | presence of the 500 charge |
| tvm.restore_index | restoreIndex | Store.rollback with the same operand order | both restored indices and failure flag |
| tvm.store_failure | storeFailure | IntegerStore.write in ordinary mode using space and non-NaN fit | space error 8 before value error 5 or success |
| tvm.write_fault | writeFault | IntegerStore.reject with the failure code | reported code or quiet suppression |
| tvm.write_index | writeIndex | IntegerStore.index on a position inside a big-endian field | source bit |
| tvm.little_index | littleIndex | IntegerStore.index on a byte and position below 8 | little-endian source bit |
| tvm.inline_width | inlineWidth | BitStore.literal with word count and raw integer | bits extracted at the selected width before trimming |
| tvm.mark_step | markStep | BitStore.trim before and after appending a bit | trimmed length |
| tvm.repeat_fault | repeatFault | BitStore.valueFault on an operand and limit | type error 7, range error 5 or success |
| tvm.repeat_bit | repeatBit | BitStore.fill with tag 2 and valid arguments | exact repeated payload passed to BitStore.append |
| tvm.inline_fault | inlineFault | BitStore.inline with payload completeness and required references computed from the opcode | code 6 exactly on incomplete payload or insufficient references |
| tvm.end_operand | endOperand | SpecialEnd.outcome assuming valid content | underflow or type error before content checks |
| tvm.pruned_width | prunedWidth | SpecialEnd.pruned with width from the mask population | acceptance including references, mask and depth checks |
| tvm.merkle_width | merkleWidth | SpecialEnd.merkle with supplied ordered hashes and zero-depth children | acceptance including arity and payload |
| tvm.depth_ok | depthOk | SpecialEnd.depths with a leading byte pair | depth at most 1024 and the remaining list valid |
| tvm.special_fault | specialFault | SpecialEnd.outcome with tag 4 and nonzero flag | code 8 only on a required but invalid special cell |
| tvm.data_header | dataHeader | DataPush.layout on the opcode | header width in bits |
| tvm.data_refs | dataRefs | DataPush.layout on the opcode and second byte | reference count |
| tvm.data_octets | dataOctets | DataPush.layout with the third byte below 256 | encoded byte count |
| tvm.data_fault | dataFault | DataPush.run on this layout with at most four required references and budget covering the exception | truncation exactly on code 6 with base plus 50 spent |
| tvm.data_cold | dataCold | DataPush.run with exact byte and reference counts, at most four references and no follow-up call | spent gas including optional cold read and final charge |

### Control flow, loops and registers

[VMFlow](check/bridge/VMFlow.lean) assigns a numeric code to each
Lean continuation route. The fault projections use the argument order
and tags of the replay driver. The register and exit projections below
state where the driver restricts an otherwise wider Rattle input.

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.flow_conts | flowConts | Flow.conts on the operation index | required continuations |
| tvm.flow_args | flowArgs | Flow.args on the operation index | required stack arguments |
| tvm.flow_price | flowPrice | Flow.width on the operation index | base gas |
| tvm.flow_fault | flowFault | Flow.fault using both arities, stack length, null test and mixed tags on operation 15 | exact underflow and type priorities |
| tvm.flow_path | flowPath | Flow.route on the same condition | route encoded by pathCode |
| tvm.target_refs | targetRefs | RefFlow.need | reference count |
| tvm.target_stack | targetStack | RefFlow.takes | continuation count |
| tvm.target_fault | targetFault | RefFlow.fault using reference and continuation arities with the conditional operand tag | truncation before stack and type checks |
| tvm.target_path | targetPath | RefFlow.route on the selected branch | route encoded by targetCode |
| tvm.target_cold | targetCold | RefFlow.charge for each encoded route | optional 100-unit load and marker charges |
| tvm.target_view | targetView, targetCursor | RefFlow.view | residual bits and reference cursor |
| tvm.arg_count | argCount | ArgFlow.count with token 256 denoting all available elements | selected count |
| tvm.arg_bad | argBad | ArgFlow.bad on a count token | type or range fault |
| tvm.arg_literal | argLiteral | ArgFlow.literal on a count token | literal price |
| tvm.arg_priority | argPriority | ArgFlow.fault with missing argument and continuation flags | any nonzero preliminary fault is final |
| tvm.arg_cont | argCont | ArgFlow.fault after zero preliminary fault | remaining continuation and pass-count checks |
| tvm.arg_entry | argEntry | ArgFlow.entry with split operations 0, 1 and 6 | entry copy charge |
| tvm.arg_restore | argRestore | ArgFlow.restore with at most 255 saved and 256 requested elements | restore copy charge |
| tvm.arg_tail | argTail, argMarker | ArgFlow.plan after successful argument checks on a returning call, excluding jumps, direct returns and continuation count 2 | saved length, surviving suffix length and markers |
| tvm.throw_form | throwPrice, throwArg | ThrowFlow.price and hasArg on indices 0–14 | price and explicit argument bit |
| tvm.throw_fault | throwFault | ThrowFlow.fault on number and condition tokens | underflow before type and range checks |
| tvm.throw_taken | throwTaken | ThrowFlow.takeBranch on indices 0–14 | selected condition |
| tvm.throw_finish | throwGas, throwExit | ThrowFlow.run using its price, operand fault and branch decision | gas and exit including the 65536 exhaustion sentinel |
| tvm.loop_count | loopFault, loopCount | LoopFlow.fault and count on the encoded argument | operand fault and normalized count |
| tvm.loop_price | loopPrice | LoopFlow.setup | final setup charge |
| tvm.loop_skip | loopSkip | LoopFlow.plan skip predicate with normalized repeat count or original input | initial skip bit used in loopReturn |
| tvm.loop_return | loopAlt, loopTail | LoopFlow.plan for status 0 or 1 using the initial skip and early-exit conditions | return code and final stack length including the optional caller marker |
| tvm.loop_step | loopStep | Builder.spend from zero with cumulative gas as the first charge, budget at most 4096 | cumulative gas including a new charge exactly when the previous total is covered |
| tvm.register_valid | regValid | Register.legal | permitted register index |
| tvm.register_saved | regSaved, regWeight | Register.saved on indices 0–7 | corresponding mask bit |
| tvm.register_fault | regFault | Register.fault with legal immediate indices below operation 9, index validity for 9–11 and mask validity thereafter | exact fault order including immediate mask priority |
| tvm.register_marker | regMarker | Register.tag with the live-value flag | marker value |
| tvm.register_destination | regDestination | Register.selfSave with destination comparison on operations 6–8 | exact self-save condition |
| tvm.register_literal | regLiteral | Register.op on operations 9–11 or 13 | literal charge before the trailing 26 |
| tvm.exit_slot | exitSlot | ExitFlow.slot on operations 0–2 with the selected return and occupied flag | saved marker or zero |
| tvm.exit_saved | exitSaved | ExitFlow.saved with the selected return | slot saved bit |
| tvm.exit_hook | exitHook | ExitFlow.hook on operation at least 3, modes 0–1 | hook bit |
| tvm.exit_then | exitThen | ExitFlow.plan on operations 6–7 outside fault modes 2–5 | exit status |
| tvm.exit_same | exitSame | ExitFlow.same on operations 10–11 | additional marker or zero |
| tvm.exit_resume | exitResume | ExitFlow.resumes through operation 15, modes 0–1 | resume bit |
| tvm.exit_price | exitPrice | ExitFlow.price | instruction price |
| tvm.exit_fault | exitFault | ExitFlow.plan in modes 2–5 | stack or type error code |

### Variable integers, code pages, handlers, closures, cell counts and gas

[VMRuntime](check/bridge/VMRuntime.lean) checks these decisions on the
same unsigned domains. The variable integer width comes from the signed
or unsigned Lean value. The shortest representation theorem considers
every smaller byte count. Page operands use the branch selected by the
decoder. Handler entry and operand checks precede the body decisions.

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.var_prefix | varPrefix | VarInteger.width by opcode | 4 or 5 length bits |
| tvm.var_bytes | varBytes | VarInteger.lengthFor with Bits.width at most 257 | exact shortest length if sign and prefix permit it |
| tvm.var_span | varSpan | VarInteger.read on a complete header and payload of at most 33 bytes | consumed bit count |
| tvm.var_limit | varLimit | VarInteger.width and an integral number of bytes | payload cap equivalent to fitting the length prefix |
| tvm.var_read | varRead | VarInteger.read using zero bytes on a short header | code 9 on truncation including the header |
| tvm.var_write | varWrite | VarInteger.store with length existence and rounded byte count | range error 5 before capacity error 8, or success |
| tvm.page_index | pageIndex | Page.immediate on a byte | signed value biased by 16 |
| tvm.page_debug | pageDebug | Page.payload on a byte | required debug payload |
| tvm.page_body | pageBody | Page.fault for an opcode below 256 | malformed instruction code 6 or success |
| tvm.page_select | pageSelect | Page.fault at 256 plus the immediate byte excluding 240 | unsupported page code 6 or success |
| tvm.page_stack | pageStack | Page.fault for opcode 496 with biased argument | stack, type, range or unsupported page fault, or success |
| tvm.page_finish | pageCost, pageCode | Page.run with NaN tag 4 restricted to a fault and final tag 5 | spent gas and status including exhaustion |
| tvm.catch_inputs | catchInputs | CatchFlow.params for operation at most 256 | protected input count |
| tvm.catch_count | catchCount | CatchFlow.arity for operation at most 256 | return count or available count |
| tvm.catch_setup | catchSetup | CatchFlow.added | number of setup entries |
| tvm.catch_entry | catchEntry | CatchFlow.entry for operation at most 256 | underflow, type fault or success |
| tvm.catch_saved | catchSaved | CatchFlow.saved for operation at most 256 with enough inputs | depth retained under the protected inputs |
| tvm.catch_reason | catchReason | CatchFlow.arity on the protected stack after successful entry, excluding nested failure | handler reason 2 or 11, or ordinary return 0 |
| tvm.catch_exit | catchExit | CatchFlow.execute after successful entry for operation at most 256 | body, handler or trailing throw status |
| tvm.closure_literal | closureLiteral | ClosureFlow.literal | sum of literal costs including missing operand |
| tvm.closure_operand | closureOperand | ClosureFlow.operand | type, range or success code |
| tvm.closure_pair | closurePair | ClosureFlow.entry after missing operands are excluded and the pair check fails | first operand error in evaluation order |
| tvm.closure_bind | closureBind | ClosureFlow.entry with present and valid operands | argument binding status |
| tvm.closure_need | closureNeed | ClosureFlow.need with bound count at most depth and at most one in mode 2 | extra stack demand including delayed failure |
| tvm.closure_spill | closureSpill | ClosureFlow.spill | excess over 32 entries |
| tvm.closure_jump | closureJump | ClosureFlow.execute on valid non-returning entry with sufficient extra arguments | jump spill charge in the execution trace |
| tvm.closure_return | closureReturn | ClosureFlow.execute on a valid returning entry | last spill charge or zero for an exact return |
| tvm.size_type | sizeType | DataSize.entry operand type guard | 7 on mismatch or 0 |
| tvm.size_entry | sizeEntry | DataSize.entry | ordered underflow, type and range decisions |
| tvm.size_branches | sizeBranches | DataSize.distinct for shapes 0 through 8 | number of distinct branch identifiers |
| tvm.size_cells | sizeCells | DataSize.cells on those shapes | cell count including any separate root |
| tvm.size_bits | sizeBits | DataSize.bits on those shapes | total bit count |
| tvm.size_links | sizeLinks | DataSize.rootRefs | reference count including repetitions |
| tvm.size_refs | sizeRefs | DataSize.refs on shapes 0 through 8 | total reference count |
| tvm.size_visits | sizeVisits | DataSize.visits | bounded traversal count with sentinel 40 |
| tvm.gas_prefix | gasPrefix | GasFlow.prelude | full prefix charge before clipping |
| tvm.gas_operand | gasOperand | GasFlow.operand | operand fault code or success |
| tvm.gas_bound | gasBound | GasFlow.budget for operation 1 | requested limit capped by the maximum |
| tvm.gas_budget | gasBudget | GasFlow.budget | effective budget |
| tvm.gas_early_commit | gasEarlyCommit | GasFlow.run after paying the prefix and instruction with valid operand | commit bit on entering the suffix or failing the new budget |
| tvm.gas_suffix | gasSuffix | GasFlow.suffix with its additional charge paid | cost before finish and corresponding stack transition |
| tvm.gas_finish | gasFinish | GasFlow.finish when a throwing suffix can pay the first 26 | final increment of 5 or 76 |
| tvm.gas_fault | gasFault | GasFlow.finish with throwing suffix | total cost including an unpaid first charge |

### Parameters, global state, addresses, dictionary tags and division

[VMState](check/bridge/VMState.lean) uses the driver projections. Direct
parameter selectors are below 273 and allow shapes 0–5. Nested reads
use selectors 273–288 and shapes 0–8. Address header values are the
first eleven bits padded on the right. The input harness remains
responsible for extracting these projections from native values.

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.param_slot | paramSlot | ParamRead.slot | parameter tuple index |
| tvm.param_cost | paramCost | ParamRead.price | instruction price |
| tvm.param_outer | paramOuter | ParamRead.read on the outer tuple, before nested access | shape code including missing and mistyped parent |
| tvm.param_error | paramError | ParamRead.read on the projected input | exact failure, null or number including nested selection |
| tvm.param_value | paramValue | ParamRead.run on paid successful reads | returned scalar after the retained witness |
| tvm.param_charge | paramCharge | ParamRead.run | gas including unpaid instruction or handler |
| tvm.param_status | paramStatus | ParamRead.run | status including exhaustion |
| tvm.param_width | paramWidth | ParamRead.run on paid successful reads | trailing 32 only for selector 17 |
| tvm.global_fault | globalFault | GlobalReg.fault | index type, range or missing operand error |
| tvm.global_fee | globalFee | GlobalReg.charge | update fee including null extension |
| tvm.global_size | globalSize | GlobalReg.values | post-operation tuple length |
| tvm.global_read | globalRead | GlobalReg.old | old item or zero for absent |
| tvm.global_value | globalValue | GlobalReg.item | replacement or preserved item |
| tvm.global_suffix | globalSuffix | GlobalReg.run after a paid instruction and valid operand | gas after tuple and trailing instruction costs |
| tvm.global_cost | globalCost | GlobalReg.run | total charged gas on all paths |
| tvm.global_status | globalStatus | GlobalReg.run using the total cost | final status |
| tvm.address_span | addressSpan | Address.span | length including the header |
| tvm.address_kind | addressKind | Address.accepted | accepted tag for the operation |
| tvm.address_shape | addressShape | Address.fits combined with addressKind | slice bound and exactness including references |
| tvm.address_entry | addressEntry | Address.entry with builder size at most 1025 and sentinel 1025 for reads | operand status |
| tvm.address_space | addressSpace | Address.valid after operand selection | capacity test with two-bit absent address or full span |
| tvm.address_fault | addressFault | Address.fault | operand, shape or store error including quiet suppression |
| tvm.address_flag | addressFlag | Address.flag | no flag or encoded quiet result |
| tvm.address_workchain | addressWorkchain | Address.wc on a standard header in 1024–1279 | biased signed workchain |
| tvm.wire_entry | wireEntry | DictWire.error on a fitting one-bit field | operand refusal before capacity checks |
| tvm.wire_valid | wireValid | DictWire.fits on a builder or slice and projected tag | capacity or availability |
| tvm.wire_fault | wireFault | DictWire.error with operand tags 0–3 | operand fault before capacity or quiet result |
| tvm.wire_form | wireForm | DictWire.output after success for operations 0–7 | output layout |
| tvm.wire_flag | wireFlag | DictWire.output under the same conditions | quiet flag |
| tvm.wire_bits | wireBits | DictWire.output under the same conditions | written or consumed bits |
| tvm.wire_refs | wireRefs | DictWire.output under the same conditions | written or consumed references |
| tvm.wire_cost | wireCost | DictWire.run using its fault code | staged gas including setup and exceptional end |
| tvm.div_entry | divisionEntry | Division.fault before numeric results | mode, stack, type and shift faults |
| tvm.div_width | divisionWidth | Division.run using its numeric outcome | instruction charge in the gas trace |
| tvm.div_product | divisionProduct | Division.values operand selector | multiplication opcodes 3–5, 10 and 11 |
| tvm.div_power | divisionPower | Division.values for operation at most 12 | exact numerator and denominator selection including powers of two |
| tvm.div_select | divisionSelect | Division.select | quotient, remainder or both in order |
| tvm.div_diff | divisionDiff | two byte operands and incoming borrow | single-digit subtraction identity with outgoing borrow |
| tvm.div_round | divisionRound | Division.positive after divisor normalization, with exactness and twice-remainder comparison | signed quotient adjustment for floor, nearest with ties toward positive infinity, and ceiling |
| tvm.div_status | divisionStatus | Division.fault after valid entry with selected quotient and remainder availability | numeric fault or quiet success |

The division relations do not prove the byte-array loop, sign extension,
validity of the emitted words, or the conversion between the input and
an unbounded integer. The dictionary observations describe the one-bit
HashmapE wrapper, leaving trie traversal and serialization separate.

### Configuration and dictionary queries, updates and prefixes

[VMDicts](check/bridge/VMDicts.lean) uses the same transaction context
and dictionary fixtures as Machine. Configuration roots have the single
key 19. Dictionary reads and writes use zero, one or two eight-bit keys
in insertion order 42 and 170. Prefix lookups compare the first three
bits with 010 and 110. The caller supplies the length and top bits of
the same input. Decoding a general serialized dictionary is outside
these relations.

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.query_error | queryError | ConfigQuery.error with the argument category | missing, type, range or successful result |
| tvm.query_load | queryLoad | ConfigQuery.run load list for the entry status | cold charge or zero |
| tvm.query_width | queryWidth | ConfigQuery.run with queryError and queryLoad | base width and total charged gas even under exhaustion |
| tvm.query_form | queryForm | ConfigQuery.output with hit for a normal lookup of 19 | first result tag |
| tvm.query_gas | queryGas | ConfigQuery.gasPrice | simple or full gas fee |
| tvm.query_storage | queryStorage | ConfigQuery.storage | rounded fee for cells, bits and time |
| tvm.query_forward | queryForward | ConfigQuery.forward | simple or full forwarding fee |
| tvm.query_original | queryOriginal | ConfigQuery.original | original forwarding fee from the selected schedule |
| tvm.read_mode | readMode | DictRead.mode | slice, signed or unsigned mode |
| tvm.read_rank | readRank | DictRead.number with a byte key | natural rank with signed bias 128 |
| tvm.read_allowed | readAllowed | DictRead.eligible after ranking the byte key and candidate | match or inclusive or strict neighbor in the chosen direction |
| tvm.read_order | readOrder | DictRead.candidates | ascending flag |
| tvm.read_choose | readChoose | DictRead.pick on eligible present leaves, reversing order for signed keys | selected leaf or zero |
| tvm.read_mask | readMask | DictRead.root with up to two keys and removal bit | remaining mask or sentinel 4 |
| tvm.read_neighbor | readNeighbor | DictRead.reads on a successful neighbor search | extra load and full read sequence |
| tvm.read_route | readRoute | DictRead.route | continuation tag |
| tvm.update_hit | updateHit | DictWrite.has | membership before update |
| tvm.update_apply | updateApply | DictWrite.allow | permission to insert or replace |
| tvm.update_mask | updateMask | DictWrite.mask | resulting key bits |
| tvm.update_nodes | updateNodes | DictWrite.nodes | number of newly built cells |
| tvm.update_old | updateOld | DictWrite.old | previous value tag |
| tvm.update_flag | updateFlag | DictWrite.flag | omitted or encoded outcome |
| tvm.update_builder | updateBuilder | DictWrite.setup | builder initialization charges |
| tvm.update_error | updateError | DictWrite.fault | operand status before metering |
| tvm.trie_match | trieMatch | DictPrefix.lookup on a bit list with length and projected top-three pattern | leaf tag or no match |
| tvm.trie_edit | trieEdit | DictPrefix.change | whether the update applies |
| tvm.trie_cells | trieCells | DictPrefix.modify with up to two keys and the computed change flag | number of 500-gas allocations |
| tvm.trie_base | trieBase | DictPrefix.base | base gas |
| tvm.trie_fault | trieFault | DictPrefix.error | operand status or required match failure |
| tvm.trie_route | trieRoute | DictPrefix.route | chosen continuation |
| tvm.trie_cut | trieCut | DictPrefix.cost on valid subtree operations at or above 10, with trim for 11 | rebuild flag determining the complete cost list |
| tvm.trie_used | trieUsed | DictPrefix.layout on operations 4 through 9 except 8 | consumed prefix length with hit and route |

### Action lists, child execution and public operation interfaces

[VMEffects](check/bridge/VMEffects.lean) checks the same driver
projections as Machine. The action model observes c5 construction
before the action phase. Child execution uses the selected PUSHINT
or THROW programs. The remaining profiles use fixed public fixtures.
The relations cover VM routing, charges, statuses and selectors for
expected outputs. The digests, signatures, group values, proof results
and other primitive outputs are supplied by those fixtures. No relation
here establishes the implementation or security of a primitive.

The public-operation table has selectors 0–17 and input categories 0–5.
The pairing table has selectors 0–23 with categories 0–3 for charging
and 0–1 for successful results. Extension selectors are 0–6, with
categories 0 and 1 for complete inputs and 2 for missing inputs. Finite
table proofs use Lean's kernel evaluator on those domains. The extension
profile excludes exhaustion partway through a body.

| Rattle function | AnTT | Lean target and input relation | Result or refusal |
| --- | --- | --- | --- |
| tvm.action_legal | actionLegal | Action.valid | legal mode including fee estimation |
| tvm.action_append | actionAppend | Action.append | whether c5 grows |
| tvm.action_mode | actionMode | Action.mode | serialized mode |
| tvm.action_fee | actionFee | Action.fee | fee for the selected message |
| tvm.action_fault | actionFault | Action.fault with amount index at most 6 and actionLegal | operand, mode, amount or capacity status |
| tvm.action_tag | actionTag | Action.tag | action constructor |
| tvm.action_bytes | actionBytes | Action.reserveSize for successful reserve operations, amount index at most 6 | length of the encoded amount |
| tvm.action_depth | actionDepth | Action.costs with actionAppend | message reads, append charge and final return |
| tvm.child_base | childBase | Child.base | entry price |
| tvm.child_reject | childReject | Child.reject | early operand or mode status |
| tvm.child_limit | childLimit | Child.limit | gas available to the child |
| tvm.child_spent | childSpent | Child.spent | gas spent by the child |
| tvm.child_charge | childCharge | Child.debit | capped parent charge |
| tvm.child_extra | childExtra | Child.values | selected stack before count adjustment |
| tvm.child_status | childStatus | Child.result with all values requested below mode 256 | child status including gas, throw and underflow |
| tvm.child_slots | childSlots | Child.slots | returned register mask |
| tvm.digest_route | digestRoute | Digests.route | fixture selector |
| tvm.digest_error | digestError | Digests.error | operand, length or shape error |
| tvm.digest_setup | digestSetup | Digests.setup | repeated setup charges |
| tvm.digest_width | digestWidth | Digests.layout | returned byte width |
| tvm.digest_reverse | digestReverse | Digests.layout | reverse-order bit |
| tvm.digest_append | digestAppend | Digests.layout | append bit |
| tvm.digest_snake | digestSnake | Digests.snake | cell read and byte charge |
| tvm.digest_base | digestBase | Digests.run with digestError | entry width within total charged gas |
| tvm.public_op | publicOp | PublicOps.op | effective operation |
| tvm.public_base | publicBase | PublicOps.base | entry price |
| tvm.public_operand | publicOperand | PublicOps.operand | operand status |
| tvm.public_gas | publicGas | PublicOps.price after publicOp | body tariff |
| tvm.public_bad | publicBad | PublicOps.bad after publicOp | invalid fixture flag |
| tvm.public_point | publicPoint | PublicOps.point on selectors at least 6 after excluding bad inputs | result tag |
| tvm.public_key | publicKey | PublicOps.layout below selector 6 | key tag |
| tvm.public_flag | publicFlag | PublicOps.layout with the effective success bit | encoded flag |
| tvm.bls_error | blsError | PairingOps.run | operand status in the metered result |
| tvm.bls_early | blsEarly | PairingOps.early | early refusal before body cost |
| tvm.bls_batch | blsBatch | PairingOps.batch | batch charge for the supplied count |
| tvm.bls_verify | blsVerify | PairingOps.price on non-batch selectors outside 4–21 after entry | verification tariff |
| tvm.bls_group | blsGroup | PairingOps.price on non-batch selectors 4–21 after entry | tariff by group and local selector |
| tvm.bls_flag | blsFlag | PairingOps.kind for 0, 2, 3 and 22 | fixture boolean tag |
| tvm.bls_point | blsPoint | PairingOps.kind for group-local selectors below 6 | result tag after group offset |
| tvm.bls_map | blsMap | PairingOps.kind for group-local selector 6 | mapped result tag |
| tvm.ext_ml | extML | VMExtensions.price for 0 and 2 | body tariff including the alternate example |
| tvm.ext_falcon | extFalcon | VMExtensions.price for 1 | body tariff including authentication |
| tvm.ext_lms | extLMS | VMExtensions.price for 3 with 24 cells and 1067 units | fixed body tariff |
| tvm.ext_poseidon | extPoseidon | VMExtensions.price for 4–6 with path flag for 6 | body tariff |
| tvm.ext_width | extWidth | VMExtensions.run after complete payment and valid entry | output width and tag |
| tvm.ext_output | extOutput | VMExtensions.tag for complete inputs | output tag |
| tvm.ext_budget | extBudget | VMExtensions.admissible with projected body price and empty flag | admitted budget |
| tvm.ext_terminal | extTerminal | VMExtensions.run on admitted budgets | total charge including terminal costs |
| tvm.checkpoint_save | checkpointSave | Checkpoint.save with a paid event tag and two slot markers | snapshot live on tag 5, otherwise keep the saved marker |
| tvm.checkpoint_publish | checkpointPublish | Checkpoint.publish with final status and two slot markers | publish live on 0 or 1, otherwise use the checkpoint |
| tvm.checkpoint_resume | checkpointResume | Checkpoint.resume with jump flag and target exit kind | whether to execute the caller suffix |
| tvm.checkpoint_status | checkpointStatus | Checkpoint.status with target exit kind, resume flag and caller fault flag | fully funded exit code |
| tvm.nested_width | nestedWidth | Nested.width on the one-based frame level | short or long PUSHCONT charge |
| tvm.nested_dispatch | nestedDispatch | Nested.dispatch on protected and handler exit codes | skip, catch or propagate |
| tvm.nested_exit | nestedExit | Nested.result with protected, handler and suffix codes | enclosing exit code |
| tvm.nested_finish | nestedFinish | Nested.finish on a segment exit code | implicit return or exception charge |
| tvm.credit_limit | creditLimit | Credit.limit with selector, previous budget and cap | proposed total budget |
| tvm.credit_pay | creditPay | Credit.pay with cumulative charge and both budgets | whether the step is funded |
| tvm.credit_left | creditLeft | Credit.left with paid selector and outstanding credit | clear on limit update or retain on COMMIT |
| tvm.credit_snapshot | creditSnapshot | Credit.snapshot with paid selector and saved flag | set on COMMIT or retain |
| tvm.repeat_route | repeatRoute | RepeatPair.route with inner mode, count and break flag | complete, break locally, escape or throw |
| tvm.repeat_delta | repeatDelta | RepeatPair.delta with inner mode and count | inner increments per outer visit |
| tvm.repeat_visits | repeatVisits | RepeatPair.visits with route and outer count | visit count before fuel truncation |
| tvm.repeat_status | repeatStatus | RepeatPair.status with effective route and outer break flag | normal, alternate or thrown exit |

Three auxiliary proofs relate natural logarithms to magnitude width,
signed and unsigned widths to mathematical bounds, and multiplication
by a positive power of two to widening the destination. A fourth proves
the four dictionary output fields together. These four auxiliary results
are separate from the function correspondences.

The controls raise the enabled decode charge, lower the dynamic
operand limit, accept a negative unsigned input, and reverse the
slice data capacity check. Three more reverse the reference-index
comparison, allow a 1024th builder bit and increase a data header by
one bit. The control-flow edits lower a price boundary, reject throw
number 65535 and permit register 6. Three edits shorten a
variable length prefix, waive the first closure spill and reduce the
throw cost by one. Four more change the price at selector 18, treat
a mistyped builder as missing, reject a fourth dictionary reference
and round negative ties away from zero. Four more move the
oversized-input exception to the wrong query, halve the divisor
for the neighbor selector, omit a cell during a split and ignore a
required prefix match. The final six reject the highest valid estimation
mode, accept an oversized child mode, reroute a digest, move a public
operand exception, charge a batch on early refusal and swap two
extension result tags. Each must fail its named AnTT equality
and Lean theorem before the original succeeds again. The unsigned
interpretation, extraction and rendering code, input projections and
manual choice of corresponding contract clauses are trusted. The
conditional tuple code uses the two pinned result implications. This
check assumes those conditions hold in the caller. It does not prove
wire decoding, the native interpreter or all output stack values.

### Replay command 2034

The final restored TVM pass in `check/vm_map.py` also checks the division
driver. The three byte expressions in [Driver.antt](check/bridge/Driver.antt)
are manual projections of the pinned [replay source](tvm_replay/src/main.rt).
AnTT checks each generated expression against its declaration. Lean uses
the same expressions alongside the existing comparison, digit and division
decisions. Moving the invalid result marker from byte 32 to 31 must fail
both checks before restoration. The 40 named replay proofs are separate
from the public TVM function inventory.

[ReplayBytes](check/bridge/ReplayBytes.lean) relates the byte operations to
integer arithmetic. [ReplayDivision](check/bridge/ReplayDivision.lean)
tracks the 520 bit positions of a 65-byte quotient and proves
`commandExact` for the complete list input to the modeled dispatcher.
Both sides share the admission checks and rendering. The admitted records
have a 64-bit key, bounded control fields and four 33-byte operands with
sign byte 0 or 255. Cases outside those guards yield no modeled record.
The equality covers status, charges and returned words for admitted inputs.
It does not verify the text parser, extraction from Rattle or compiled code.

### Mixed replay records

The restored TVM pass composes the division model with forty-eight more
commands. Each route uses the earlier route as its fallback. Each
`routeExact` proof relates the driver calculations to their Machine
counterparts at the same decoded inputs.

| Commands | Lean namespace | Operations |
|---|---|---|
| 2000, 2002, 2005, 2006, 2008, 2009 and 2024 | ReplayPayload | Literals, slice operations, metadata and variable integers |
| 2001, 2003, 2004 and 2007 | ReplayFixed | Arithmetic, capacity, windows and loads |
| 2010–2014 | ReplayCells | Cold loads, builders and stores |
| 2015 and 2017 | ReplayVariable | Special cell completion and control flow |
| 2016 | ReplayPush | Data push and continuation probes |
| 2018–2020 | ReplayFlow | Reference targets, argument passing and exceptions |
| 2022–2023 | ReplayControl | Registers and exit flow |
| 2021 and 2048 | ReplayLoops | Single and nested loops |
| 2025 | ReplayPage | Debug payloads and page selection |
| 2030–2035 | ReplayState | Parameters, globals, addresses, dictionary wire fields, division and configuration queries |
| 2036–2038 | ReplayDict | Dictionary reads, updates and prefix operations |
| 2039–2040 | ReplayEffects | Actions and child execution |
| 2028–2029 | ReplayRuntime | Data size and gas |
| 2026–2027 | ReplayBinding | Exceptions and closures |
| 2041–2044 | ReplayCalls | Fixture selectors, charges and opaque result words |
| 2045–2047 | ReplayCheckpoint | Checkpoints, nested exceptions and initial credit |

[ReplayPage](check/bridge/ReplayPage.lean) handles command 2025 with
four arguments. The projection uses CP0 with tracing disabled. It
separates immediate selection from the stack selector, accounts for a
NaN prefix and distinguishes a final instruction from a trailing push.
A direct nonzero page cannot return normally with the default table.
The stream uses the same numeric key convention as the other routes.
The native page command prints the original key text, so the comparison
uses canonical decimal keys within that range.

A separate checkpoint result assumes a paid COMMIT, PUSH c5 and POP c4
prefix and valid roots. Its cost is 78. The incoming stack in that
result is the suffix below any consumed operand. On success the live
root pair is selected. A failure keeps the saved pair and exhaustion
reports the cumulative attempted charge. This is a projected settlement
rule with the entry conditions supplied by the caller.

[ReplayLoops](check/bridge/ReplayLoops.lean) handles the five arguments
of 2021 and the six of 2048. The meter stops at the first unpaid step.
For 2021 the projected trace uses a bounded prefix for large repeat
counts and for countdowns starting at zero. The truncation proof uses
positive cycle costs. The sentinel bound assumes a budget at most 4096.
For 2048 an induction over outer visits accounts for early exhaustion,
value updates and the final charge. Each inner visit uses an expanded
list of costs. The translation from the driver loops to these traces
still requires source comparison.

[ReplayCells](check/bridge/ReplayCells.lean) handles commands 2010–2014
with 6, 7, 7, 39 and 10 arguments respectively. The stack entries
of 2010–2013 use signed tokens. A nonnegative value n becomes 2n and
−(n+1) becomes 2n+1. The stack theorem recovers every signed entry.
Keys, exit codes and charges keep their original values. The bit store
proof shows that all entries of its stack are nonnegative.

Like 2025, command 2010 prints the original key text. The comparison
requires canonical unsigned decimal keys below 2^64.

The opening model charges a cold load before checking the special flag.
Nonzero markers set the flag. The
[builder](check/bridge/ReplayBuilder.lean) and
[store](check/bridge/ReplayStore.lean) routes restrict the projection
to 19 and 18 supported opcodes respectively. Other selectors in these
two families are outside the comparison domain even if the driver
accepts them. A refusal in the projection need not imply a driver panic.
Both routes account for setup and conditional allocation.
For 2011, selectors 56–63 subtract three from each nonzero count
after setup and operand checks. The projection refuses counts 1 and 2
if that subtraction is reached, even for an unselected count. Earlier
returns keep their original result. This avoids treating unsigned
underflow as a saturating natural number subtraction.
[Integer stores](check/bridge/ReplayInteger.lean) consume 32 low bytes
and one sign byte, which must be 0 or 255. The proof covers byte order,
width checks and quiet restoration.
[Bit stores](check/bridge/ReplayBitStore.lean) combine the low and high
32-bit words before checking literal width and trimming the payload.
These are proofs of the numeric driver calculations against Machine.
They do not settle differences between native implementations.

[ReplayFixed](check/bridge/ReplayFixed.lean) adds four commands to the
same stream. Their stack entries use the signed encoding above.
Commands 2003 and 2007 also echo key text in the driver, so the same
canonical key restriction applies.

* Command 2001 has 72 arguments. [ReplayOperand](check/bridge/ReplayOperand.lean)
  and [ReplayNumeric](check/bridge/ReplayNumeric.lean) cover 42 selectors.
  [ReplayWidth](check/bridge/ReplayWidth.lean) reuses the existing width
  scan. The two input words contain 32 low bytes and one sign byte each.
  The projection takes the low byte before checking signs. A NaN tag
  requires budget 1000 and a left NaN requires a binary operation.
  The latter restriction narrows the comparison relative to the parser.
  [ReplayArithmetic](check/bridge/ReplayArithmetic.lean) emits 65 bytes
  per numeric result on success, no bytes for NaN and one value on error.
* [ReplaySlices](check/bridge/ReplaySlices.lean) handles seven fields
  for capacity checks and six for fixed and dynamic slice loads.
  [ReplayWindow](check/bridge/ReplayWindow.lean) handles nine fields for
  windows. These routes keep the original argument order, including
  the precedence of a missing operand over a type error.

[ReplaySpan](check/bridge/ReplaySpan.lean) computes the argument count
from a fixed header and up to two payloads. For two payloads the first
stage also consumes the next count. Each stage may inspect only the
prefix it consumes. Appending a suffix to a complete row therefore
preserves its span. The layouts for 2000, 2002, 2005, 2006, 2008, 2009
and 2024 have eight separate checks.

[ReplayVariable](check/bridge/ReplayVariable.lean) checks special cell
completion (2015) and control flow (2017). It compares supplied child
labels byte for byte and checks depths. The header lengths are five and
four. The payloads contain the rounded byte count plus 32 bytes per
reference for 2015, and the declared argument list for 2017.

[ReplayPush](check/bridge/ReplayPush.lean) handles 2016 with three header
fields and the declared code bytes. It reuses the bit store scan. The
comparison uses the data push model's supported reference counts and
continuation bodies. A shape that the model excludes can still yield an
early budget error in the driver before a later shape assertion.
On an unsupported call body the driver can even print part of a row
before rejecting it. Only complete rows are compared.
These three routes keep the natural output values.

[ReplayPayload](check/bridge/ReplayPayload.lean) routes the other seven
variable layouts. The two-bitstring cases check both declared lengths
and every bit. Keys use canonical decimal u64 values for comparison.
The driver echoes key text for 2002, 2005, 2006, 2008 and 2009.

* [ReplayLiteral](check/bridge/ReplayLiteral.lean) covers 2000 after byte
  narrowing for selectors 112 through 133. Selector 128 permits at most
  one argument. The wire observation keeps natural bytes. The two paths
  share the byte representation. The specification path checks the
  decoded signed value or NaN, status and gas against Machine.
* [ReplayCompare](check/bridge/ReplayCompare.lean) handles 2002.
  [ReplayVectors](check/bridge/ReplayVectors.lean) handles 2005, 2006,
  2008 and 2009. These proofs reuse Machine for immediate unpadding,
  numeric loads and slot ranking. The metadata check requires the
  selected slot to exist, with up to four slots. The standalone reader
  further requires the slot count implied by the full mask. Labels are
  opaque sequences of 32 supplied bytes.
* [ReplayVarLoad](check/bridge/ReplayVarLoad.lean) and
  [ReplayVarInt](check/bridge/ReplayVarInt.lean) cover 2024 with at most
  1000 gas, a bit payload for reads or a 33-byte word for writes.
  All six commands other than 2000 use the signed stack encoding above.

[ReplayCalls](check/bridge/ReplayCalls.lean) covers 2041 through 2044.
Command 2041 takes four selectors and a budget of at most 800.
The others take two selectors and a budget capped at 4000 for 2042
or 100000 for 2043 and 2044. The routes share selector guards.
For 2041 through 2043, the raw loop charges a supplied sequence up to
and including the first unaffordable event. The proof relates it to
the Machine receipt for any supplied status, fees and opaque result
words. A failed receipt hides the supplied words. For 2044, the raw
path checks the partial budget interval separately. If the initial
34 units are paid but the extension price cannot be paid, the stream
refuses the row. Falling short of the initial or final charge instead
returns status 14. The printed fields are the unsigned key, status,
charge and result words. No theorem here derives the external values.

All 49 dedicated commands from 2000 through 2048 now have a positive
header width by `ReplaySpan.dedicated`. The input restrictions of
each execution model still apply.

[ReplayStream](check/bridge/ReplayStream.lean) proves that both
streams agree on every list of natural numbers at every fuel limit.
`boundary` shows that a row consumes exactly its declared width.
`cutRow` rejects every strict argument prefix of a complete row with
positive fuel, even if the cut removes a length field.
`mixed` relates rows to their concatenated tokens given sufficient fuel.
`retained` preserves the outputs of a completed prefix when the remaining
tokens are rejected or outside these routes. An unknown opcode with fuel
remaining is outside this model. A truncated record or invalid key is
refused. The two streams share framing, so sixty-nine independent compile-time
checks fix the widths, two-record output, truncated suffix, key limit and
outside case. With a completed prefix, a trailing key and command 2025
without its four arguments now produce a refusal. An unknown command
still stops outside the model. Both preserve the completed prefix.
The inventory now checks 383 replay results including the
40 for division. Source extraction remains separate.

[ReplayText](check/bridge/ReplayText.lean) adds a canonical ASCII
interface to the numerical stream. A request line is a list of command
line arguments separated by single spaces, with no trailing separator.
The empty line represents no arguments. Each key is unsigned decimal
below 2^64. Each opcode and argument is unsigned decimal below 2^32.
Only zero can start with a zero. Even keys echoed as strings must meet
this convention for comparison. Noncanonical forms such as a leading
plus sign can be accepted by a host parser and are outside this claim.

`wordIff` characterizes exactly the accepted byte sequences.
`boundaryText` proves that a record leaves an arbitrary suffix intact,
including a following key wider than 32 bits. `retainedText` preserves
a completed prefix even when later arguments are malformed.
`printed` composes any list of width-correct records within these
integer ranges with the existing expected results, including a refusal.
Output rows use one space between fields and end in LF. For 2001–2013
and 2024 the stack printer reverses the signed tags after the key, status
and charge. Other rows use unsigned decimal. The proof uses the existing
command projections and the declared rendering convention. It does not
verify the host formatter, shell tokenization or behavior outside each
projection's domain.

For 2022 and 2023 the [control projections](check/bridge/ReplayControl.lean)
require additional shape conditions beyond the source range checks.
For registers, either the kind is at least 9 or the register is legal.
Kinds 12 and 13 require an index at most 7. Mode 3 requires kind 2 or a
kind at least 11. For exit flow the model accepts modes 0 and 1, modes
2 through 5 for kinds below 12, and mode 6 for kinds 3 through 5.
A refusal outside these shapes makes no prediction about the native
driver. The register loop proof relates repeated charging to the gas
limit. The exit proof checks the marker, cost and output together.

[ReplayFlow](check/bridge/ReplayFlow.lean) handles unsigned 32-bit budgets.
Command 2018 checks target reference and stack requirements, including
the checks inside the native helper. It relates bit selection on a
32-bit word to signed division and accounts for the first unaffordable
step. Command 2019 covers argument counts, stack restoration and fault
priority. The model excludes kinds 2 and 8 when the continuation field
is 2. It makes no prediction about native rejection in these cases.
Command 2020 checks the exception number, argument and charged result.

## Variable record boundaries

[RecordSpan](check/bridge/RecordSpan.lean) checks framing for ten
commands outside the fixed-width mixed replay stream. Commands 2000,
2006, 2008, 2015, 2016, 2017 and 2024 select a payload length from a
fixed header. Commands 2002, 2005 and 2009 read another length after
the first variable field. Each metadata slot in 2009 occupies 33 tokens.

Each length calculation sees only the prefix available at that stage.
A complete row retains its width under arbitrary suffixes and a strict
prefix of that row is refused. Given a row count, the scanner recovers
the original rows in order and leaves all trailing tokens unchanged.

The proofs operate on lists of natural numbers. They check structural
lengths only. A successful split says nothing about key bounds, argument
validity, command execution or metering. These ten layouts do not raise
the number of commands handled by ReplayStream.
