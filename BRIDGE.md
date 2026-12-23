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

## Forty-five protocol decisions

Run `python3 check/decision_map.py` with the controlled toolchain. This
additional check runs in check/verify.sh. It needs the Rattle checkout
and the TOS source at f076bc6d. It is separate from the hosted Lean
inventory. The hosted evidence controls parse the pinned sources and check
the declaration inventory without running the two kernels. The runner pins all eleven Rattle source files so a change
to argument order, widths, preconditions or clauses requires review.

| Rattle function | AnTT | Lean target and input relation | Result |
|---|---|---|---|
| validator.vote | pair | RATOS.incompatible on two SlotVote values, tags 0–2 and hash equality when both carry hashes | 2 conflict, 1 duplicate, 0 compatible |
| validator.parent | parent | RATOS.parent with Boolean occupancy encoded as 0 or 1, evidence 0–2 and through reaching slot iff every bit in the interval is set | 0 ready, 1 wait, 2 reject |
| validator.recover | recover | RATOS.step at event 9, phase 0–8 | durable phase |
| validator.step | step via normal and recover | RATOS.step for phases 0–8 and events 0–10 | next phase or denial marker 9 |
| restart.action | action | Restart.action on the original phase, with recovered phase supplied to Rattle and the same conflict bit | action code including refusal |
| recovery.transition | next and emit | Recovery.advance and Recovery.emit on the same event | next cursor and emitted index, with the chain length for no emission |
| recovery.acknowledge | ack | Recovery.acknowledge with sent at most ready, position, message ID, published head ID and durability | new acknowledgment cursor, unchanged on mismatch, gap, empty queue or interruption |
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
reservation decrement into an increment, reversing the cell link, or
comparing a cache entry with strict inequality must fail both checks independently
before the original passes again. The parser, renderers and interpretation of the
primitive operations are trusted. The separate Rattle proofs establish
the implementation contracts. Storage, network delivery and production
callers are outside these equalities.

For the sum, ratio, descriptor length, byte append and metadata offset,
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
bytes. They use the partial-byte flag without checking the payload contents. The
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
