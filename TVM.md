# Round 12 · Codepage zero and selected instruction bodies

[TVM decision maps](BRIDGE.md#tvm-decisions) connect all 291 public Rattle functions in tvm/src/lib.rt to Lean. Run `python3 check/vm_map.py --inventory` for the complete list of checked correspondences.

**Partial.** The [interval inventory](check/vm/coverage.tsv) covers codepage
zero as initialized without debugging. Columns give hexadecimal start,
exclusive end, minimum version (zero means no wrapper), base instruction
width, dispatch coverage and body status. All 756 intervals have a dispatch
rule, including 122 unassigned intervals. Of 634 assigned intervals, 18
have signed arithmetic models, 50 have stack models, 34 have null or tuple
models, eight have integer literal models, 26 have comparison or NaN
models, 20 have bit logic or width models, ten have shifts or powers,
eight have extrema or absolute value models, 18 have slice comparisons,
nine inspect slice capacity, twelve cut or split slices, three remove a
prefix, six read references or runs of equal bits and three load slices.
Six more cover integer loads and eight inspect cell metadata. Six cover
cell loading and slice completion. Nineteen cover builder capacity,
appends and conversion. Eighteen cover reference, slice and builder
stores and five cover integer stores. Three repeat bits and two store
inline constants. One covers ENDXC. Eight push code constants.
Sixteen model initial returns, conditional selection, calls and jumps.
Fourteen cover referenced control flow, residual code and bit jumps.
Ten cover argument counts and captured continuations.
Ten cover uncaught exceptions.
Sixteen cover projected loop bodies.
Thirty-two cover selected control register operations.
Sixteen cover continuation composition, exit hooks and dictionary dispatch.
Eight cover variable integer loads and stores.
Five cover debug instructions and code page selection.
Two cover exception handlers.
Eight cover argument binding, slice conversion and return stack splitting.
Four count storage for ordinary cells and slices.
Four cover gas limits, consumption and explicit commit.
Thirty cover parameter reads through c7 and the incoming message tuple.
Four cover global variable access and c7 readback.
Sixteen cover message address loads, parsing, rewrites and stores.
Eight cover dictionary wrappers.
Thirteen cover signed division and remainder.
Thirteen cover configuration queries with fixed c7 witnesses.
Eleven cover small dictionary reads, removals and dispatch.
Thirteen cover small dictionary writes.
Twelve cover prefix dictionaries, constants and one-bit subdictionary cuts.
Seven cover VM output actions and two cover child invocations.
Ten cover public seed and digest fixtures. Eighteen cover signature and
point interfaces. Twenty-four cover BLS public fixtures. Seven cover
PQ verification and Poseidon2 examples. Each assigned interval now has
some body evidence. Many projections are deliberately finite. This count
does not imply complete input coverage, client agreement or proof of all
instruction semantics. CLEVEL, XLOADQ,
STBREFQ, STBREFRQ, integer stores, STZEROES, STONES, ENDXC and
FA52–FA55 have known discrepancies in the pinned native replay.
An interval can describe many parameterized instructions. No interval is
excluded on an assumption that its body is unreachable.

## Evidence by interval

Run `python3 check/vm_catalog.py --tsv` for 634 assigned rows. The
[family index](check/vm/families.tsv) joins the interval table to each
projection. A row gives the half-open opcode range, minimum version,
width, example domain and examples still outside the model. The
`public_vectors` column flags the four families using public primitive
fixtures. The 122 unassigned ranges have dispatch checks only.

* `lean_family` names the dispatch and family properties from
  [Machine.lean](check/vm/Machine.lean). `rattle_family` lists the
  corresponding group of decision functions and `antt_direct` lists
  the specifications referenced directly in their contracts. Helpers
  shared across body groups are indexed under their primary family.
  These family references do not trace calls or establish that every
  property holds for every opcode.
* `listed_maps` and `pending_maps` follow the decision map inventory.
  A listed map addresses a decision function. Whole-instruction
  equivalence remains open even if a row has no pending maps.
* `case_sources` points into `check/`. The expected model counts are
  per group and include the three compound rows that run only in Lean
  and Rattle. Open differences are separate. Native counts are **per
  replay group and per client**, across versions 16 and 17.
  Several rows share a group. Never add these figures across rows.
  `open_group` flags 16 affected intervals across seven groups of
  native disagreements on the pinned executors (Rust 8db0f1bb).
  These are historical observations. A later pair can agree on some
  of these cases. An empty entry does not establish universal agreement.

The default command checks the index only. To require the exact native
receipt lines as well, add `--log path/to/suite.log` from a timed full
run. That option checks paired model rows, matching and open group
markers and exit status. The full CI audit separately checks the
remaining proof, build and tool provenance records.

## Evidence

* [BLS interfaces](check/bls_cases.py) cover F93000–03, F93010–18,
  F93020–28 and F93030–31. Each version runs 770 examples including
  one or two terms, public signatures and aggregates, a changed message,
  group identities, scalar zero and one, empty stacks and null operands
  where applicable. The models check charges, fault order and result
  tags. Group-operation fixtures use public blst 0.3.16 outputs and the
  map examples use the ce2b5d61 client test vectors. Mixed identity
  multiexponentiation and general batch sizes are outside this profile.
* [Extension interfaces](check/custom_cases.py) cover F93100–03 and
  F93200–02 in 126 examples per version. Each operation uses two fixed
  public examples from the f076bc6d conformance fixtures, plus empty
  stacks. The comparator pins the input stacks and checks exact outputs.
  Examples use suite 1, a fixed LMS H20/W4 tariff profile, and depth-one
  paths. The models check fetch, underflow, aggregate tariff, return and
  result shape. For complete stacks the admitted budgets either fail
  the 34-gas fetch or pay the entire body. Partial cell-read exhaustion
  is excluded. Neither group implements the cryptographic primitives.
  The primitive outcomes are fixture assumptions. Each group adds twenty
  Lean properties and eight AnTT contracts. The [interface maps](check/bridge/VMEffects.lean)
  check the public selectors, prices and tags.
* The [extension pair audit](check/extensions/README.md) separately
  covers partial cell-read exhaustion for these fourteen complete stacks.
  It runs every ordered pair with BLKSWAP, probes each cumulative charge
  and checks the complete result labels. The Lean cache theorems allow
  repeated reads and distinguish rebates from the first unpaid fee.
  Arbitrary new instruction operands remain outside the fixture check.

* [Seeds and digests](check/digest_cases.py) cover F810, F811, F814,
  F815, F900–F904 and F916 with 3,298 cases per version. RANDSEED
  exposes the resulting seed after each update. The profile uses the
  fixed seed 1, six integer operands, ordinary cells, one or two
  SHA256C chunks and SHA-256 or SHA-512 extended hashing, including
  reverse, append and stack-selected forms. Python hashlib computes
  the public expected digests. The models select receipt layouts and
  charge sequences. They do not implement hashing.
* [Public operations](check/signature_cases.py) cover F910–F915,
  F920–F926 and B7F921–B7F925 in 5,248 cases per version. Public
  Ed25519 and P-256 fixtures include valid and changed messages.
  Public secp256k1 fixtures exercise recovery and a public-key tweak.
  Ristretto255 cases include ordinary and quiet forms, point and
  scalar results, and zero scalars. The decision models take the
  cryptographic outcomes of these fixed fixtures as given. They
  check VM costs, faults, flags and output selection. The comparator
  also requires exact native values. Each group adds twenty Lean
  properties and eight AnTT contracts. The [interface maps](check/bridge/VMEffects.lean)
  cover VM decisions. Algorithm internals and general cryptographic
  correctness remain outside this evidence.

* [VM actions](check/action_cases.py) cover FB00, FB02–FB04 and FB06–FB08.
  The 1,451 cases per version include mode, reference and value errors,
  zero, one, two and fifteen-byte reserve amounts, fee estimates
  versus appends and a referenced body. Each receipt is checked against
  an independently serialized action in c5, including mode and reference
  order. c4 stays empty on success. Native replay uses one action,
  ordinary cells and fixed prices in the configuration profile.
* Lean encodes tag, mode, reserve size, amount and library fields
  and reads them back under the supplied field widths. The previous
  c5 chain is the first reference, followed by an optional supplied
  child. The field bits fit in 296 bits for accepted fixtures. The
  estimate-only send and its emitting counterpart differ by the
  500-unit cell creation charge.
* A second interpreter executes charge, append and COMMIT events.
  One command agrees with the original exit and gas at every budget.
  The sequence model assumes supplied operands and cold reads for each
  command. It charges an implicit return only once. Successful execution
  builds the newest action first, omitting estimates. A first invalid
  command prevents later writes. After a paid COMMIT, failure restores
  the saved chain when no later commit intervenes. These results do
  not cover native multi-command execution, warm caches, c4 updates,
  transaction action processing, serialization code or digest values.
* The guarded interpreter takes a supplied c4 and a non-null chain
  rooted at an empty c5 cell. Commit requires both levels to be zero
  and both depths within the inclusive limit. A chain fits exactly
  when its length and every child depth plus its one-based position
  from the newest action fit. Admissibility of the complete chain
  implies admissibility at each earlier checkpoint. In that case
  guarded execution agrees with the event interpreter for every gas
  budget. An unpaid COMMIT exhausts gas first. A paid but refused
  commit stops the projection before any handler or exception fee.
* [Child calls](check/runvm_cases.py) cover the DB4 and DB50 ranges.
  The 1,894 cases per version include both entry forms at all 512 legal
  modes, out-of-range examples, omitted arguments, parent exhaustion,
  child gas limits, a throwing child, and return count underflow. A
  single child starts with two integers and executes PUSHINT 7 or
  THROW 13. The parent retains a sentinel. The child gas returned on
  the stack can exceed the debit to the parent. This four-way replay uses a
  single child frame.
  The two base models each have 20 Lean properties and eight AnTT contracts
  for decisions on the projected inputs. The [decision maps](check/bridge/VMEffects.lean)
  compare these contracts with Machine. Byte decoding and driver
  correspondence remain open.
* Lean also checks a stack projection of child return. A successful
  child with too few requested values returns a zero marker and
  status -3 while retaining its committed roots. A child that exits
  abnormally passes at most the top value. Optional data, actions and
  gas follow the status. The caller pays the smaller of actual gas and
  the child limit plus one, then the stack copy fee and implicit return.
  With two transferred integers, both short programs agree with the
  decoded single-frame model for all budgets and legal modes.
* A finite sequence of nested calls takes the valid operands and
  previous snapshots of each parent as inputs. The proof computes the
  exact least budget to enter the leaf with a requested allowance,
  including caps that make entry impossible. Reaching the leaf requires
  at least 66 units per parent. If every return is fully funded, the
  model unwinds to the same stack and gas bill as a bottom-up fold,
  with at least 71 units per parent including implicit return. This
  condition suffices for successful unwinding. The caller may also
  complete after a capped child runs out of gas. The model assumes
  fixed limits, eligible parent roots and no additional cache charges.
  It excludes arbitrary child code, general continuations,
  arbitrary c7, gas credits and implicit code references.
* A separate [two-call replay](check/restore_cases.py) compares
  the Lean interpreter with both native clients. For each version,
  4,640 unique inputs give 3,036 successful parent exits and 1,604
  parent gas exits. Both call forms can appear at either depth.
  Integer stacks cross the 32-slot copy threshold. Return counts,
  gas limits and one-unit budget steps exercise clipped charges and
  child faults. Both native JSON results must agree. Lean checks
  exit status, gas used, commit flag and the complete integer stack.
  These additional calls do not run in Rattle.

* [Prefix dictionaries](check/dict_prefix_cases.py) cover F470–F473,
  F4A4, F4A8–F4AC and the two ranges F4B1–F4B3 and F4B5–F4B7.
  Each client replays 14,765 inputs per version on v16 and v17.
  Prefix keys 010 and 110 can match exactly or leave a suffix.
  Cases cover short and unrelated inputs, conflicting updates, calls
  versus jumps, missing code or references, unchanged and rebuilt
  roots, and exhaustion. Ordinary dictionaries use the read profile
  with a one-bit cut and all three key forms, retaining or removing
  that bit. Constant forms reference a nonempty dictionary at width
  eight. Lean checks lookup, eligibility, allocation,
  gas and selected result paths. For an abstract binary trie, dropping
  a prefix agrees with looking up the concatenated key. Keeping the
  prefix preserves exactly the matching subtree. Edits outside that
  prefix have no effect on the subtree. The two three-bit keys agree
  with this traversal for every binary witness and leave the expected
  suffix. Lean also identifies the successful budget threshold for
  every projected read, write and prefix operation. An exhausted list
  of charges stops at its first unpaid item. Eight AnTT contracts cover lookup,
  edits, node count, base cost, fault, route, cut cost and consumption.
  [VMDicts](check/bridge/VMDicts.lean) checks these relations.
  These proofs exclude byte encoding, native hashes, general
  continuations, native trees beyond these fixtures and driver
  composition.

* [Dictionary writes](check/dict_write_cases.py) exercise thirteen
  intervals starting at F412, F41A, F422, F42A, F432, F43A, F441,
  F445, F449, F44D, F451, F455 and F46D. Each client replays 16,188
  requests per version on v16 and v17. The update profile uses the
  same roots as the reads, targeting either key 42 or 170. It covers
  unconditional set, replace on hit, add on miss, old-value returns
  and optional reference deletion. Builder inputs execute NEWC,
  STSLICE and an exchange before dispatch. Comparisons include root
  hashes, exact old slices or references, flags, cold loads, cell
  allocation, stack errors and exhaustion during setup and updates.
  Lean checks conditional mutation, key preservation,
  masks, result layout and selected charges. An abstract trie stores
  values at finite bit paths and prunes empty branches. On trees with
  no redundant empty branches, equality of all lookups gives tree
  equality. Writes to different keys commute, even if one path is a
  prefix of the other. Restoring the previous binding recovers the
  original tree. The projection uses eight-bit keys. Its two mask bits
  agree with membership of 42 and 170 after each update. Eight AnTT contracts
  cover membership, permission, mask, fresh nodes, old value, status,
  builder setup and input error. [VMDicts](check/bridge/VMDicts.lean)
  checks these relations.
  The projection assumes ordinary cells and eight-bit keys. It does
  not prove arbitrary dictionary encoding, rendering or hashing.

* A second Lean representation combines each chain of unary nodes
  without values into a single edge labeled with its bit path.
  Expansion and compression invert each other on the two canonical
  domains. Equality of all lookups determines the compressed tree.
  Traversal strips an entire edge label before the next branch.
  Modifying the binding on the expanded tree and compressing again
  preserves other lookups. Undo restores the original canonical tree.
* On the three root shapes and the two update keys, the modeled cold
  loads equal the number of edges visited. The allocation count is
  the number of changed edges in the new tree, with identical subtrees
  reused. The cost adds the selected setup, opcode, a further load on
  deleting from a fork, and return. This comparison concerns labeled
  bit paths. It leaves native edge headers, allocation algorithms,
  arbitrary key sets and aliasing outside the metering proof.

* [Dictionary reads](check/dict_read_cases.py) cover the eleven intervals
  starting at F40A, F459, F462, F469, F474, F482, F48A, F492, F49A,
  F4A0 and F4BC. Each client replays 14,314 requests per version on
  v16 and v17. The three input roots have no entries, key 42 alone,
  or keys 42 and 170 in separate branches. Signed ordering reverses
  these two keys. Tests distinguish inclusive and exclusive neighbors,
  reference and inline values, unchanged and rebuilt roots, cold
  loads, reloads, key materialization and handler or continuation gas.
  A body pushes 7 or 8. An instruction after the dispatch pushes 6,
  making a jump distinguishable from a call or miss.
  Lean checks key eligibility, order, removal and selected cost and
  continuation paths. Direct hit and miss decisions agree with trie
  lookup. Every returned key names an existing leaf, even for ordered
  searches. Removing that key gives the projected mask. Reinsertion
  of the original binding recovers the tree. Eight AnTT contracts cover
  mode, signed rank, eligibility, order, selection, root mask, neighbor
  charge and routing. [VMDicts](check/bridge/VMDicts.lean) checks these relations.
  The projection assumes eight-bit keys and ordinary cells. Driver
  composition, stack rendering and hashes, compressed native tries and
  general continuation execution are outside these proofs.

* [Configuration queries](check/config_cases.py) cover F832–F833,
  F83400–F83402, F835–F838, F83A–F83C and F880. Each client executes
  2,736 requests per version on v16 and v17. The projection supplies
  singleton roots keyed by 19, an extra balance of 123, three history
  entries, five signed global IDs and two sets of prices. Gas prices
  use one flat prefix and an extended record. Reads start cold.
  The fixtures construct the observed c7 fields directly and do not
  constitute an authenticated chain configuration.
  Twenty Lean theorems include rounding bounds, the flat gas threshold,
  the forwarding lump sum, signed ID boundaries, missing keys and gas
  exhaustion. Eight AnTT contracts cover entry, lookup cost, encoding
  width, result shape and four fee calculations. [VMDicts](check/bridge/VMDicts.lean)
  checks these relations. The fixtures use a 16-bit
  size parameter up to 65,533, a 2^63 fee probe, and selected stack faults.
  The driver, configuration parsing, tuple and cell rendering, arbitrary
  prices, deep dictionaries, repeated calls and malformed c7 values
  are outside the proofs.

* [Division](check/division_cases.py) covers the eight A9 and five
  B7A9 intervals. Each client executes 27,544 cases per version on
  v16 and v17. The corpus includes every immediate shift encoding
  and result selector, signed 257-bit endpoints, a full-width
  product and addend, zero divisors, dynamic shift errors, quiet
  overflow, missing and null operands and gas boundaries.
  The 48 division properties in Lean include signed reconstruction, remainder
  bounds after normalizing the divisor, nearest ties toward positive
  infinity and projections where only the quotient overflows.
  Eight AnTT contracts cover fault selection, instruction width,
  product and shift selection, output choice, digit subtraction,
  magnitude rounding and overflow handling.
  The Rattle driver implements binary long division in 65 bytes.
  Lean reconstructs the multiply-add, detects a negative numerator
  by the sign bit in byte 64 and proves that the descending scan of
  520 bits yields the Euclidean quotient and remainder of magnitudes.
  Restoring signs and adjusting the magnitude agrees with signed
  division for all three modes when the divisor is nonzero. The proof
  also checks digit borrow, doubling, magnitude reads and comparison.
  A shift of the minimum value by 256 followed by addition of the
  minimum gives −2^512 − 2^256. Its top byte is 254. Testing for 255
  alone would return a remainder of 2 instead of 1 for quiet floor
  division by 3. The suite keeps 216 extra inputs around this boundary.
  Python checks the signed results independently with integer
  arithmetic. The selection of inputs, compiled loops, bit writes,
  NaN input propagation and arbitrary stacks are outside these proofs. A 33-byte output
  representing positive 2^256 denotes NaN in the replay format.

* [Dictionary wrappers](check/dict_wire_cases.py) cover F400–F407.
  STDICT appends a tag and an optional root reference. SKIPDICT,
  LDDICTS and PLDDICTS consume or extract that wrapper. LDDICT and
  PLDDICT return the root or null. A short wrapper makes LDDICTQ keep
  the input with a false flag and PLDDICTQ return only the flag.
  Each client replays 6,288 requests per version on v16 and v17,
  including the four-reference and 1,023-bit boundaries, missing
  roots, nulls, operand errors and gas cutoffs.
  The 20 Lean properties cover the chosen projection, including
  decoding the size of an appended suffix. The [general wrapper
  proof](check/vm/GeneralWire.lean) adds 36 declarations over arbitrary
  bit strings and reference types. Reading successive stored fields
  recovers their original references and leaves the suffix untouched.
  It checks capacity failures, quiet reads and gas thresholds for the
  wrapper commands. For every input accepted by the driver guard, the
  concrete projection agrees with the scalar model on status, gas and
  stack output. Dictionary contents and gas for surrounding code
  remain outside this proof. Eight AnTT contracts
  cover entry, capacity, faults, layout, flags, consumed or stored
  dimensions and cost. The driver supplies the presence bit and
  combines results. Python renders stack objects and their hashes.
  Inputs use ordinary cells, zero initial offsets and fixed root
  witnesses. The proofs exclude those adapters, content identity,
  dictionary trie validity and arbitrary VM execution.

* [Message addresses](check/address_cases.py) cover FA40–FA49 and
  FA50–FA55 on v16 and v17. Loads leave trailing bits and references
  in the remainder. Parsing and rewriting require the complete slice.
  Tests exercise all 512 external lengths on LDMSGADDR and PARSEMSGADDR
  and their quiet forms, every signed workchain byte, absent and
  truncated fields, disabled anycast and variable addresses, optional
  nulls, builder space, operand errors and gas boundaries.
  The [Lean model](check/vm/Machine.lean) has 20 properties. Eight
  AnTT contracts cover spans, tags, slice boundaries, operand checks,
  capacity, faults, flags and signed workchains. The model receives a
  padded 11-bit header, actual length, reference count and eight payload
  words. Python supplies these projections and renders slice windows,
  tuples and builder hashes. The Rattle driver combines the helpers and
  charges the setup, opcode, return or handler. These adapters, arbitrary
  initial offsets and exotic cells remain outside the proofs.
* Each version has 13,056 matching address requests and **324 open
  differences**. For FA52–FA55 the C++ reference requires exactly 267 bits
  and no references for a standard address. Rust accepts trailing bits or
  references when the entire slice fits and appends them. With enough gas
  a non-quiet store can change the exit code, fee and commit decision. Quiet
  stores can change the output stack. The [separate comparison](check/address_cases.py)
  requires the exact receipts from both engines, including exhausted
  budgets. The 648 disagreements across versions do not count as matches.
  See `5c96280f` in `crypto/vm/tosops.cpp` and `ce2b5d61` in
  `vm/src/executor/serialization.rs`. Recheck the open cases when
  changing either engine.

* [Global registers](check/global_cases.py) cover GETGLOB, GETGLOBVAR,
  SETGLOB and SETGLOBVAR. A trailing PUSH c7 exposes every slot and
  the resulting length on success. Immediate indices span 1–31 and
  stack indices span 0–254. The initial tuple contains consecutive
  positive integers. Writes replace or extend it with 999, or clear
  a slot with null. A null write past the end preserves the length
  and incurs no tuple charge.
  The [Lean](check/vm/Machine.lean) properties and eight AnTT contracts
  cover this projection, including null padding, missing inputs, index
  errors and gas boundaries. Each protocol version has 4,779 distinct
  programs and contexts, for 9,558 calls per client.
* Lean relates the c7 observation to quiet tuple reads and replacements
  by decoding the null tag to zero. For the projected positive initial
  values and a valid write, running one step with final readback returns
  the same receipt as the single-instruction model at every budget.
  A separate proof follows finite write sequences with supplied operands.
  A write costs 26 plus the charged length. Each step costs at most 281
  for initial tuples of length at most 255 and valid indices. Readback
  and return add 31 once. At sufficient budget the result reveals the
  latest write to each slot. Below that threshold the result reports
  exhaustion and the attempted charge. Native replay still covers one
  operation at a time. No proof covers arbitrary TVM objects, the cost
  of creating the operands, register rollback or native write histories.
* [Parameter reads](check/param_cases.py) exercise all 289 encodings
  in F820–F830, F839, F88100–F881FE and F890–F89F. These include the
  named short forms, GETPARAMLONG and CONFIGDICT, which pushes a
  32-bit key width after reading slot 9. The witness places the selected
  entry last in c7[0] or c7[0][17]. Missing entries, non-tuple parents,
  nulls and distinct integers exercise the lookup order. Eight budgets
  distinguish the instruction charge, the return and the exception
  handler. Each version checks 14,256 requests for 28,512 calls per
  client. The [Lean](check/vm/Machine.lean) model walks tuple entries.
  Eight AnTT contracts check the selector, prices, lookup errors and
  projected values. The observation uses zero to encode a successful
  null and positive tags for the chosen integers. These examples do
  not cover arbitrary returned tuples, cells or slices, or validate
  the transaction context that supplies c7.
* [Gas programs](check/gas_cases.py) exercise ACCEPT, SETGASLIMIT,
  GASCONSUMED and COMMIT with no credit, default registers and normal
  execution after acceptance. They vary the initial and maximum budgets,
  force an exception after a commit and observe exhausted instructions,
  handlers and implicit returns. Each version adds 19,888 requests, or
  39,776 calls per client. The 20 [Lean](check/vm/Machine.lean) properties
  and eight AnTT contracts concern the projected programs. They exclude
  nonzero credit, early exit on acceptance and invalid committed cells.
* [Storage statistics](check/data_size_cases.py) compare CDATASIZE,
  SDATASIZE and their quiet forms on ordinary graphs with a chain of
  up to 30 cells. They cover repeated references, overlapping tails
  and separate records with equal contents. The slice root counts its
  bits and references but costs no cell visit. The model checks type
  precedence, missing operands, NaN, negative and wide bounds, quiet
  failure, overflow and gas at individual cell loads. Each version
  contributes 32,960 distinct requests for 65,920 calls per client.
  [Lean](check/vm/Machine.lean) connects the projected formulas to
  a work list that visits a representation only at first occurrence.
  It proves the exact reachable set for graphs with a supplied finite
  cover and at most four outgoing edges per reachable vertex. A bound
  on list operations is the number of initial references plus four
  times the cover length. This bound counts popped entries, excluding
  the cost of membership tests. Reordering or repeating roots preserves
  the three totals. Reducing the cap takes a prefix of the visit order.
  For the witness family, the scan agrees with chain, branch, root and
  slice counts. Exhaustion stops at the first unpaid charge.
  The eight AnTT contracts describe the projected graph family.
  Representation identifiers are inputs. Native traversal, identity
  computation, exotic cells and partially consumed slices remain open.
* [Closure programs](check/closure_cases.py) exercise SETCONTARGS,
  SETCONTVARARGS, SETNUMVARARGS, BLESS, BLESSARGS, BLESSVARARGS,
  RETURNARGS and RETURNVARARGS. Every immediate is represented.
  Distinct integers expose the order of captured and supplied arguments
  on JMPX. A continuation already requiring one argument distinguishes
  immediate overflow from a failure delayed until the jump. DEPTH shows
  the split before an implicit return restores the saved prefix.
  The harness supplies at most 255 initial items. Larger stacks use
  charged literal pushes. Code slices come from PUSHSLICE. Each version
  runs 79,022 distinct requests, for 158,044 calls per client.
* [Lean](check/vm/Machine.lean) checks count limits, fault priority,
  delayed demand, stack lengths and order, and exhaustion.
  [AnTT](tvm/specs/Lib.antt) checks eight helpers for operand validation,
  binding, demand and prices. The [Rattle driver](tvm_replay/src/main.rt)
  computes the stack and ordered costs. These contracts exclude the driver,
  arbitrary control data, the initial stack loader and the native VMs.
* The Lean sequence model also composes SETCONTARGS with no demand
  constraint until the last binding. It proves preservation of earlier
  captures, exact remaining prefix and accumulated depth, and permutation
  of the complete input when JMPX uses all remaining arguments. Copies
  are charged on the cumulative stack only for nonzero moves. An early
  shortage stops at the binding. A shortage of remaining arguments
  after successful binding stops at the jump. For one immediate binding
  with up to 255 initial values this agrees with the projected program.

* [Catch flow cases](check/catch_cases.py) cover TRY and all 256
  TRYARGS count pairs. Distinct integers identify the caller's saved
  prefix. The ordinary body pushes 7, the handler pushes 8 and the
  caller pushes 9. A throw from the body, a second throw from the
  handler and a throw after either return use different codes. A missing
  return value enters the handler with code 2. A second return underflow
  must escape. We check stack and operand errors, the exit code, Gas
  and commitment for 55,746 requests per version, 111,492 per client.
* [Lean](check/vm/Machine.lean) uses lists for the saved caller, return
  suffix and exception values. Its 18 theorems include operand priority,
  stack lengths, a caught return failure and restoration of the outer
  handler. [Rattle](tvm_replay/src/main.rt) builds the charge sequence
  and ordered stack for each program. [AnTT](tvm/specs/Lib.antt) checks
  parameter decoding, operand counts, entry errors, saved depth,
  exception selection and exit. The contracts exclude the replay parser,
  gas driver, arbitrary continuation bodies and the native interpreters.

* [Code page cases](check/page_cases.py) cover FE00 through FFFF on CP0
  with tracing disabled. Each native VM runs 107,414 requests per version,
  214,828 in all. These include every immediate selector, all 65,536
  signed 16-bit stack selectors, both range boundaries, NaN, a missing
  operand and a null. Each debug string length has an exact fit, all
  shorter byte lengths and a following marker instruction. The marker
  checks the resumed cursor. We compare the full stack, exit status,
  commitment and Gas. Both native receipts must agree.
* [Lean](check/vm/Machine.lean) models signed page selection and charges
  each step up to the first unpaid one. Its 18 theorems include rejection
  of truncated strings, successful return and exception costs.
  [Rattle](tvm/src/lib.rt) uses biased selectors and explicit Gas cutoffs.
  The [AnTT contracts](tvm/specs/Lib.antt) cover the page index, string
  extent and availability, page selection, stack errors, charge and exit.
  These contracts operate on decoded operands. They exclude debug output,
  code cell parsing and the native VM implementation.

* [Variable integer cases](check/var_cases.py) cover FA00 through FA07
  on ordinary slices and builders. Each client runs 14,488 distinct
  requests per version, 28,976 in all. The cases exercise each 4-bit
  and 5-bit length, every shorter payload length, signed and unsigned
  byte boundaries, a trailing bit pattern, empty values, stack and
  type errors, NaN, exact and insufficient capacity and Gas boundaries.
  The comparison checks the complete integer and slice cursors on read,
  the builder length, children and digest on write, and the exit code,
  Gas and commitment flag. Each pair of native receipts must agree.
* [Lean](check/vm/Machine.lean) selects the first representable length.
  Its 31 theorems include minimality, bit positions in both fields,
  rejection before capacity checking and the first unpaid step.
  The byte count equals the rounded mathematical width. The modeled
  writes use at most 15 or 31 bytes and read back with any trailing bits.
  A complete binary field can have redundant bytes. Re-encoding never
  lengthens it and reproduces its exact bits iff its length was minimal.
  Both reads yield the same 33 value bytes and advance by their respective
  lengths. A one-byte zero normalizes to an empty body.
  [Rattle](tvm_replay/src/main.rt) computes the bit width and rounds up
  to bytes. [AnTT contracts](tvm/specs/Lib.antt) cover prefix size,
  byte rounding, field extent, range limit and read and write errors.
  The driver checks the 257-bit input width and five-bit length bounds.
  Parsing the test inputs, constructing digests and the complete native
  VM transition remain outside these contracts.

* [Exit flow cases](check/exit_cases.py) cover EDF0 through EDFB and
  four dictionary dispatch intervals. Short continuations push 7, 8
  or 9 and use explicit RET or RETALT. The result distinguishes which
  code ran and whether the caller resumed. We observe the full stack,
  exit status, commitment flag and Gas. Both clients must produce
  identical complete receipts on versions 16 and 17.
* BOOLAND, BOOLOR and COMPOSBOTH run with fresh and prefilled slots.
  For COMPOSBOTH on the alternate path, the second body runs twice.
  Its ordinary return still finds the saved c0. For ATEXIT, ATEXITALT
  and SETEXITALT we save the hook, replace both live slots and jump to
  the hook. The distinct markers distinguish saving one slot from two.
  THENRET and THENRETALT bypass a caller marker. INVERT swaps the
  exits. BOOLEVAL resumes the caller, which increments the boolean so
  true appears as 0 and false as 1. SAMEALT and SAMEALTSAVE differ
  when the captured continuation uses a replaced c1.
* Install a short continuation in c3 and pass every unsigned 8-bit
  or 14-bit selector through CALLDICT, JMPDICT and PREPAREDICT where
  applicable. The test invokes the prepared target via EXECUTE or
  JMPX. It checks the caller marker on return and the selector below
  the body marker. Alternate returns and gas sweeps use selected IDs.
  Operand errors cover empty and mistyped stacks, including the
  two-argument depth check before the type check.
* Per version there are 76,204 distinct requests. Each client executes
  152,408 calls. [Lean](check/vm/Machine.lean) checks 20 properties.
  [Rattle](tvm/src/lib.rt) checks eight [AnTT contracts](tvm/specs/Lib.antt)
  for slot selection, restoration, hooks, return choice, saved c1,
  resumption, price and fault priority. Replay checks the composition
  of these decisions, the ordered Gas charges and the observable stack.
  The projection uses fixed target bodies and initial stacks. It does
  not model arbitrary continuation graphs, captured arguments, dictionary
  lookup inside c3 or other codepages.

* [Register cases](check/register_cases.py) exercise PUSH, POP,
  SETCONTCTR, SETRETCTR, SETALTCTR, POPSAVE, SAVECTR, SAVEALTCTR and
  SAVEBOTHCTR over c0–c3, c4–c5 and c7. Those are the 27 assigned
  intervals in ED40–EDC7. EDE0–EDE4 add the three dynamic selectors
  and two mask forms. Each client receives 48,926 distinct requests
  at each of versions 16 and 17, or 97,852 per client.
* A reader distinguishes the original register from a replacement.
  Continuations leave 7 or 8, cells are empty or contain AB, and
  tuples have length zero or one. For the mask forms each of the 256
  masks is tested against each of the seven registers and against
  missing and mistyped destinations. With bit six set, EDE3 rejects
  the mask before reading a continuation. EDE4 checks first that two
  operands exist. If a probe has replaced c2 with the marker, an
  invalid mask enters that continuation, and its jump to an integer
  reenters the handler. Each further cycle consumes 104 gas until
  exhaustion. The cases include selected unit-step budget sweeps.
* The comparator verifies the committed c4 and c5 hashes as well as
  the stack, exit status, gas and commit flag. The 16 Lean properties
  include mask selection and charge bounds, error precedence and
  concrete execution witnesses. AnTT checks valid indices, selected
  bits, fault order, destination, markers and literal cost. The
  reader and replay driver are tested. For SAVECTR, SAVEALTCTR and
  SAVEBOTHCTR saving the destination itself, the probe checks the
  initial quit and its price. POPSAVE c0 checks the new target.
  Arbitrary continuations, previously filled save slots and general
  register aliasing remain open.

* [Loop flow](check/loop_flow_cases.py) covers REPEAT, UNTIL, WHILE and
  AGAIN with their END and BRK forms (E4–EB and E314–E31B). The REPEAT
  body increments 42. The other bodies count down. UNTIL tests after
  the decrement, WHILE tests before it, and AGAIN uses IFNOTRETALT.
  Separate bodies immediately return through c1 or throw 11. Only BRK
  routes that alternate return back to the caller. Only the explicit
  body forms append the caller's 9 on normal resumption.
* Each client executes 50,364 distinct requests per version, 100,728
  in total. Inputs cover 0–32, an optional saved 100, the signed 32-bit
  REPEAT bounds and adjacent values, a missing count and a null count.
  Selected short paths sweep budgets 0–244. The maximum budget is 4,096.
  UNTIL and AGAIN starting at zero diverge until exhaustion in the
  countdown body. Lean bounds their charge trace by one cycle beyond
  the affordable 67-gas cycles. The replay driver uses a positive
  countdown longer than any affordable trace to model this case.
* Sixteen Lean theorems cover cycle costs, fuel bounds, count handling
  and concrete return, exception and exhaustion witnesses. AnTT checks
  count decoding and faults, opcode price, skipped bodies, c1 selection,
  suffix resumption and the first over-budget charge. Loop execution in
  the replay driver is tested against Lean and both native VMs. General
  bodies, invalid continuation operands, saved registers and arbitrary
  nested loops remain open. The two-layer REPEAT cases below cover
  the nearest break handler.

* [Exception flow](check/throw_flow_cases.py) covers the nine immediate
  THROW intervals F200–F2EF and the six dynamic operations F2F0–F2F5
  in a single additional interval. We exercise every 6-bit and 11-bit
  immediate and sample dynamic numbers at their boundaries. The
  initial exception continuation replaces the stack with zero or the
  argument 42. A skipped throw consumes its operands and continues
  with PUSHINT 9 and implicit return. We test missing operands, null,
  dynamic numbers outside 0–65535, zero and signed conditions, and
  exhaustion on each charge. Explicit exits 0 and 1 commit. THROW 14
  exits with 14, while exhaustion exits with -14 and the consumed gas.
* Each native VM runs 24,940 distinct requests per version, 49,880 in
  total. Fourteen Lean properties check error order, branch behavior,
  gas boundaries and outcome examples. Six Rattle postconditions cover
  instruction cost, argument presence, fault order, branch choice,
  gas and exit selection. The driver combines them and renders the
  projected stack. Replay checks the driver and encoding. Custom
  handlers, arbitrary exception values and nested continuations remain
  open.

* [Argument flow](check/arg_flow_cases.py) covers DA, DB0, DB1, DB2,
  DB34, DB36 and DB38–DB3B. It exercises every immediate encoding,
  including the different meanings of return nibble 15 for CALLXARGS
  and CALLCCARGS. Variable counts include -2, -1, 0, 254, 255 and null.
  Underflow (2), range failure (5), type failure (7) and gas exhaustion
  (-14) are separate outcomes. For instance, with a single integer in
  place of a continuation, passing one argument gives 7 for CALLXARGS
  and 2 for CALLCCARGS, which checks the required depth first.
* Each native VM runs 27,091 distinct requests per version, 54,182 in
  total. The stack starts with distinct integers, at most 255. A callee
  pushes 7 or handles the captured caller by jumping to it or dropping it
  and pushing 7. Only a resumed caller pushes 9. We check the saved prefix
  and returned suffix in order, along with exit, commit and gas. The cases
  include the 32-entry free stack allowance, moves with no copy, copying
  into a saved stack and late failure when too few results are returned.
* The first twenty Lean properties cover count interpretation, depth,
  error order, copy costs and execution witnesses. Nine Rattle postconditions check
  counts, literal costs, fault selection, copy costs and surviving slots
  against AnTT. Bytecode construction, driver composition and rendering
  are checked by replay. The projection starts with initial registers
  and short inline bodies. Arbitrary preloaded continuations, general
  call graphs and exception handlers remain open.
* Lean expands the compact prefix, suffix and marker description and
  checks it against actual stack splitting. It also composes finite
  CALLXARGS chains with a PUSHINT 7 leaf and a PUSHINT 9 on each
  resumed caller. A width calculation predicts underflow or final
  depth independently of values. A successful chain costs 23 gas
  plus 67 per frame and the outer restore fee for immediate counts.
  Inner restore fees are zero because both counts fit in four bits.
* A separate [sequence replay](check/argument_chain.py) compares Lean
  and both clients on 15,808 call chains of length two through four
  and 20,928 sequences of two, four or five bindings per version.
  Every outer call byte and final binding byte appears. Selected
  programs step gas by one, including restoration across the free
  copy threshold. The native JSON results must agree and Lean must
  match exit, gas, commit and integer stack. These additional 73,472
  calls per client across v16 and v17 do not run in Rattle.

* [Referenced control flow](check/ref_flow_cases.py) covers DB35,
  DB3C–DB3F, E300–E303, E30D–E30F and both 64-encoding groups E380–E3BF
  and E3C0–E3FF. Short inline continuations push 6, the first and second
  referenced children push 7 and 8, and the caller suffix pushes 9.
  Only a selected, previously unloaded child costs 100 gas. Tests
  distinguish a missing code reference (6), stack underflow (2), wrong
  type (7) and the first unfunded charge (-14). For JMPXDATA, JMPREFDATA
  and RETDATA the returned slice must name the original code cell with
  the correct residual bit range and reference cursor.
* Each native client receives 12,394 distinct requests per version,
  24,788 in total. Both bit polarities cover all positions 0 through 31,
  positive and negative words, null and missing input. Gas boundaries
  include positions 0 and 31. The integer operand survives a bit jump.
  The first sixteen [Lean properties](check/vm/Machine.lean) cover branch inversion,
  operand priority, gas, child order and residual code. Seven Rattle
  postconditions check the two arities, fault priority, route, cold-load
  decision and two cursor fields against AnTT. Signed bit extraction,
  driver composition and rendering are compared by replay. The domain
  uses ordinary child cells, initial return registers, magnitudes below
  2^32 and at most two input slots. Saved stacks, NaN, larger
  integers and general continuation bodies remain open.
* Lean also decodes a sequence of CALLREF, IFREF, IFNOTREF and
  IFREFELSEREF sites with supplied reference identities and literal
  conditions 0 or 1. It proves the reverse encoding and checks that skipping
  a reference leaves the cache unchanged. A selected key costs 25 units
  plus 75 on its first visit. Reordering sites with their inputs
  preserves the total bill, though stack order and the first unpaid
  charge can change. An implicit reference costs 16 units less than
  the explicit terminal JMPREF for the same selected child.
* An independent [reference replay](check/reference_chain.py) generates
  all 18,859 programs with the specified forms and at most four references
  to two ordinary marker cells. Programs end in PUSHINT 9, JMPREF
  or an implicit jump through the remaining reference. Eleven programs
  also run with every budget from 0 through 550. Of 24,920 cases per
  version, 21,894 return and 3,026 exhaust gas. Both clients agree
  on the full JSON results. Lean checks exit, gas, commit and stack.
  The additional 49,840 calls per client across v16 and v17 do not
  use Rattle. Input identity, BOC decoding, exotic cells and general
  cache histories remain outside the proof.

* [Control flow](check/flow_cases.py) covers D8–D9, DB30–DB32, DC–E2,
  E304–E305 and E308–E309 with the initial success and alternate return
  continuations. Each program ends with PUSHINT 9. The optional short
  continuations push 7 and 8. A call resumes at 9, a jump bypasses it
  and a direct return skips it. RETALT and the alternate branch of
  RETBOOL commit with exit 1. CONDSELCHK checks operand types even when
  the mismatched value would be discarded.
  We compare 8,026 distinct requests per version, including missing and
  mistyped continuations, null flags, signed integers, stack preservation
  and budgets just below and exactly at each charge. The observations
  cover exit code, gas, commit and ordered stack. Lean proves 17 properties
  of the projection, including branch inversion, selection order,
  preservation on direct returns and the 23 gas difference between the
  call and jump suffixes. Rattle checks continuation count, value arity,
  base cost, fault priority and routing against AnTT. The replay driver
  composes those decisions, charges the markers and renders the stack.
  Bytecode generation and that composition are tested by replay.
  The model excludes NaN, captured stacks, changed control registers,
  arbitrary continuation bodies and exception handlers.

* [Data pushes](check/push_cases.py) cover 88–8A (PUSHREF, PUSHREFSLICE
  and PUSHREFCONT), 8B–8D (PUSHSLICE) and 8E–9F (PUSHCONT). The inline
  cases include every length field and assigned reference count, clipped
  headers and bodies, insufficient references, slices with and without
  end markers and gas boundaries. Code cells are byte aligned, at most
  127 bytes, with distinct ordinary leaves. Successful probes consume
  all code references. The referenced slice and continuation pay a cold
  load. The model excludes cached and exotic children.
  [Lean](check/vm/DataPush.lean) and Rattle decode the raw bytes. The
  16 Lean results cover field layouts, window bounds, saved lengths,
  reference indexing under concatenation, charges and example outcomes.
  Five AnTT contracts check header bits, declared byte and reference
  counts, availability and cold loads. Full driver composition and cell
  hashing are tested. The native continuation string exposes metadata
  but omits code. To observe code and reference order, 548 inputs per
  version append CALLX, using small integers and PUSHREF in the saved
  body. Of those, 516 complete and 32 run out of gas. The D8 (CALLX) model
  above covers short continuations with the initial return registers.
  Arbitrary continuation semantics remain open. Across the eight push
  intervals each client executes 10,605
  distinct requests per version, 21,210 in total.

* CF23 (ENDXC) finalizes a builder. [SpecialEnd](check/vm/SpecialEnd.lean)
  and the Rattle driver check ordinary cells, pruned branches, library
  references, Merkle proofs and Merkle updates. Children here are ordinary
  leaves at depth zero. The [case generator](check/special_end_cases.py)
  supplies their hashes, assembles input cells and computes output digests.
  The proof scope covers operand order, masks and widths, depth checks,
  Merkle payload fields and gas boundaries. It excludes hash computation,
  arbitrary descendants, serialization and the complete driver.
  Five AnTT contracts cover operand errors, two width formulas, the depth
  limit and the special flag. All 1,024 builder lengths, 256 type bytes
  and 256 mask bytes occur in the corpus. Each client matches the model
  on 13,792 executions across v16 and v17.
  Another 84 executions are separate regression cases. On 72 early
  rejections for short data or an invalid type with insufficient creation
  gas, both clients exit at -14. C++ reports 580 gas and Rust 630. On
  12 mismatched child depths, C++ exits at 8 without committing and Rust
  commits at 585 gas. TOS d9fb7f3d checks the depth in
  crypto/vm/cells/DataCell.cpp. RTOS 4709cd72 checks the hash in
  block/src/cell/builder.rs. Its BOC reader has a separate depth check.
  Both behaviors match the corresponding comparison sources at 0488cdb7
  and 60298de3. An independent replay on the merge preview of RTOS
  [#339](https://github.com/tosnetwork/rtos/pull/339) at 5756257b resolved
  all 12 depth differences and left all 72 gas differences. The checks
  retain the pinned VM and repeat both sets on main. The newer VM
  rejects the 12 depth cases and retains the 72 gas differences.
  Lean relates the split hash and depth fields to exact leaf payloads,
  and distinguishes checking the allocation charge at 580 from checking
  after the exception surcharge at 630. The delayed branch describes
  those observed receipts. It does not derive the native implementation.

* CF20–21 append one or two references. CF40–42 append zeroes, ones
  or a specified bit. CF80–FF encode an inline slice with a 14-bit
  header and a field of 2 through 58 bits in steps of eight.
  The [replay](check/bit_store_cases.py) covers every repeat length,
  both bit values, every marker position, all-zero fields, truncation,
  missing references, invalid stack values and gas boundaries. Reference
  inputs are distinct leaves. The comparison checks the builder digest.
* Lean proves marker removal and its length bound, capacity, repeated
  contents, operand precedence, reference counts and the competing
  fault gas boundary. Every in-range binary field agrees with the
  prefix reader on marker removal. Encoding an arbitrary bit string
  with a marker and enough padding recovers it exactly when links are
  available and the destination has room. AnTT checks the field width,
  marker update, range error, repeated bit and inline operand check.
  The driver checks the payload index before selecting a bit. Driver
  composition, code assembly and digest construction are tested.
* Of 36,463 requests per version, 36,455 agree on both clients.
  In TOS d9fb7f3d crypto/vm/cellops.cpp, STZEROES and STONES check the
  length before popping the builder. In RTOS 4709cd72
  vm/src/executor/serialization.rs, stbits checks the builder type
  before the length range. With a null builder and length -1 or 1024,
  the C++ result is 5 and the Rust result is 7. The replay requires
  this difference at budgets 94 and 1,000, with every other field
  equal. At budget 93 both report gas exhaustion. STSAME agrees.
* The [fill comparison](check/vm/StoreOrder.lean) admits arbitrary
  modeled stacks. The policies differ exactly when two operands are
  available, the count is an integer outside 0 through 1023 or NaN,
  the second operand is not a builder and the instruction has at least
  76 gas. The 94 above includes a setup instruction. A missing operand
  or non-integer count never exposes a difference. On success, the
  appended bits leave all references and the stack below the operands
  unchanged. PUSHINT 0 or 1 followed by STSAME matches the count-first
  projection after adding 18 to the budget, gas used and any gas error
  argument. This compares decoded operations and their replay results.
  It does not establish native decoding or the equivalence of execution
  traces with different instruction counts.

* CA, CB, CF00–CF0F and CF28–CF2B write signed and unsigned integers.
  The [integer replay](check/integer_store_cases.py) covers every legal
  immediate and dynamic width, including zero, and both little-endian
  sizes. It tests reversed and quiet operations, exact capacity and
  overflow, malformed operands, truncated immediates, NaN and gas
  boundaries. Each version has 41,302 distinct requests.
* The [store order proof](check/vm/StoreOrder.lean) characterizes exactly
  when the two replay models differ for well-typed operands and legal
  widths. A finite value must both exceed the numeric range and require
  more space than remains. Strict NaN stores always differ, quiet NaN
  stores differ only on insufficient space. In every case, both models
  charge the same gas. A difference is visible only once the budget
  pays for setup, the instruction and the final 50 units for an exception
  or 5 for quiet return. The proof uses the replay stack encoding and
  shared bit writer. It does not decide which fault order to adopt.
* Lean proves bit positions are in range and recover the original bits
  of the width-limited residue in either byte order. It checks the
  zero-width range, fault order, quiet operand restoration and selected
  gas boundaries. For fitting values and sufficient capacity, a strict
  ordinary write followed by a consuming read of the appended field
  recovers the encoded value, cursor and reference count with an arbitrary
  suffix. Conversely, reading and rewriting any binary field reproduces
  its bits at the same width. Little-endian widths must be byte aligned.
  AnTT checks both index functions, the capacity-first
  rule and the quiet exception mask. Operand decoding, SHA-256 builder
  digests and the driver that combines these functions are tested.
* Across v16 and v17, 73,168 results agree per client. The replay also
  requires 9,436 differences. For 5,156 strict writes with two faults,
  C++ reports capacity (8) and Rust reports range (5). For strict NaN,
  C++ reports range in 60 cases and capacity in 28, while Rust reports
  4 in both groups. For 4,192 quiet writes including 48 with NaN, only
  the final flag differs. C++ returns -1 and Rust returns 1.
* TOS d9fb7f3d checks space before the value in crypto/vm/cellops.cpp.
  RTOS c696d0a3 and 8db0f1bb handle serialization errors before space
  in vm/src/executor/serialization.rs. The reference follows C++ here.
  The comparison checks each Rust difference and fails on any other
  result, including an unreviewed change to agreement.

* CC, CD and CF10–CF1F store a cell, builder or slice, in either
  operand order where supported. The [replay](check/store_cases.py)
  compares 24,938 distinct inputs per version. Across v16 and v17,
  48,912 calls per client agree. The other 964 reproduce a source
  builder mismatch on quiet overflow. Those calls are reported separately.
* Lean proves when a link fits, when an inline append fits, the order
  of the two restored operands, and when to charge 500 for finalizing
  the source builder. Link stores add one supplied child and no bits.
  Inline stores preserve both lists. A quiet overflow returns the modeled
  rollback indices and skips allocation. The exact success predicate
  accounts for setup, opcode width, allocation and return charges.
  AnTT checks the added bits and references,
  allocation predicate and rollback indices. The replay checks
  metering through setup, type and arity faults, gas exhaustion and
  representation hashes using ordinary inputs with leaf children.
  The digest calculation and native memory layout are outside the proof.
* On CF19 and CF1D with four destination references, the stack effect in
  TOS d9fb7f3d doc/tvm.tex lines 1683 and 1687 preserves the source on
  failure. C++ restores it. RTOS c696d0a3 and 8db0f1bb instead return
  an empty source with the same destination, flag and gas. In
  vm/src/executor/serialization.rs, store_br takes the builder before
  store_data checks available space. The comparison requires exactly
  that difference on the recorded rows. A change in either client
  requires reviewing those rows again.
* The [aliasing proof](check/vm/StoreOrder.lean) starts with a decoded
  ordinary slice with four references. PUSHREFSLICE, NEWC, STSLICE and
  two DUP instructions produce three copies from an empty stack or
  above an arbitrary untouched stack. CF19 or CF1D then fails quietly.
  With a cold load, the raw stacks differ exactly from 221 gas onward.
  DROP followed by DROP for CF19 or NIP for CF1D leaves the source
  on top. BBITREFS can distinguish the returned sources from 283 gas,
  even with zero data bits. Selecting the destination instead, or using
  three DROPs to inspect the untouched copy, yields equal replies at
  every budget. This compares two return policies for valid ordinary
  builders. Native sharing and bytecode decoding are outside the proof.
* StoreOrder.Aliases.retryGap starts with a four-reference destination
  and decoded builder operands. After two quiet failures, DROP removes
  the flag, SWAP aligns CF1D, and DROP NEWC CF19 replaces the destination.
  The projected child contents differ exactly for a nonempty source and
  at least 763 gas with the recorded setup fees. The projection tracks
  child contents and the untouched stack, excluding serialization and
  transaction effects. The threshold is specific to this program.
  StoreOrder.Aliases.decodedParent starts from two valid decoded slices,
  builds the operands with NEWC, STSLICE and SWAP, and derives the fees
  from the instruction list with allocation and return charges. On success
  the new parent contains no bits and exactly one reference, identified
  by the returned child contents. Below the threshold it reports the
  first unaffordable cumulative charge. Native cell identities are external.

* C8, C9, CE, CF30–CF33, CF35–CF3F and CF50 cover builder creation,
  slice appends, conversion, occupied and free space, depth and capacity
  checks. The [builder replay](check/builder_cases.py) constructs the
  builder inside the VM. It checks 31,337 distinct requests per version,
  including each fixed bit count and each legal dynamic bit or reference
  count. It distinguishes the seven-reference argument limit from the
  four-reference capacity and tests the last available bit and reference.
* Lean proves the space criterion and strict and quiet results. Starting
  from a valid builder, sequential appends succeed exactly when the
  concatenated bit and child lists fit. Both lists preserve order and
  multiplicity. A failed prefix stays failed under any continuation.
  Metering either consumes the complete charge list or stops exactly
  at the first uncovered cost. An exhausted operation exposes no
  builder result. This models the projected lists and charges. Rattle
  checks both bounds, the overflow code, free units and the ENDC charge.
  The replay also checks truncated fields, setup instructions, implicit
  return, underfunded steps, the order of the two slice payloads and
  child digests. The projection uses distinct eight-bit leaf children.
  Depth results for arbitrary subtrees, internal builder representation
  and native byte encoding are outside these proofs.

* D0, D1, D5, D739, D73A and D73B cover opening an ordinary cell,
  requiring an empty slice, consuming the first reference and reading
  special cells. The [cell load replay](check/open_cases.py) uses a cold
  cache with no library available. Each version has 1,256 cases.
  **2,476 calls per client agree** across v16 and v17. A further 36
  XLOADQ quiet failures disagree. The C++ VM consumes the input and
  pushes zero. The pinned Rust VM preserves the cell below zero, as
  described by the stack effect in TOS doc/tvm.tex at d9fb7f3d:1779.
  The model follows the C++ observation for comparison. Both outcomes
  are checked separately, including the retained digest and gas.
* Lean checks the empty-slice criterion, the removed first reference
  and preservation of the remaining order and bit cursor. The metering
  proof identifies each cold load, the success threshold and the final
  charge on return or exception. The quiet result models the C++ stack
  and leaves the recorded Rust divergence open. AnTT checks the cold charge,
  end fault and quiet output count. Inputs include pruned branches and
  a missing library. The child in the reference fixture is an ordinary
  eight-bit leaf. Repeated loads, library resolution with a populated
  dictionary and arbitrary child structure remain outside this replay.

* D764–D771 inspect depths, levels, masks and indexed hashes. The
  [metadata replay](check/metadata_cases.py) checks 1,430 distinct requests
  per version. For v16 and v17, **2,852 native calls per client agree**.
  Eight further calls reproduce a difference on pruned branches. For masks
  2, 4, 5 and 6, CLEVEL returns 2, 3, 3 and 3 in C++ and 1, 1, 2 and 2 in
  the pinned Rust VM. The latter counts set bits. The former uses the
  bit width, which Lean and Rattle also implement. These four cases per
  version are recorded separately. Any change to their pinned outcomes
  requires rechecking the discrepancy. The equality comparator remains
  strict for every other input.
* [ParentLevel](check/vm/ParentLevel.lean) models an ordinary parent mask
  as the bitwise union of three-bit child masks. For any list, including
  zero to four references, D766 in the Lean model gives the maximum child
  bit width (zero for no children), and D767 gives the union. For nonempty
  lists the union population count equals the maximum child population
  count exactly when some child carries the entire union. Width and
  population count differ precisely on masks 2, 4, 5 and 6. This assumes
  valid child masks and excludes exotic parent construction.
* Lean proves that any height assignment satisfying the local depth
  equation is unique and equals the longest path length. This includes
  an explicit assignment for nonempty witness chains. For supplied
  slots containing one depth token and 32 digest tokens, Lean proves
  each legal immediate and stack index selects exactly the corresponding
  slot. The bit width and rank at index three differ exactly for the
  four listed masks in the three-bit domain.
  Rattle checks the level, depth update and rank increment contracts.
  The replay supplies compact depth and digest tables for ordinary shared
  chains and pruned cells. Python uses hashlib for representation digests.
  Table construction, argument decoding and unsigned output conversion are
  replay evidence. These tests do not establish on-chain reachability.

* D2, D3, D700–D717 and D750–D75F read signed and unsigned
  integers, including zero-padded preloads and little-endian words.
  The [integer load replay](check/integer_load_cases.py) compares
  23,574 distinct requests per version. It includes every fixed width
  from 1 to 256, dynamic widths starting at zero through the signed
  257-bit or unsigned 256-bit limit, and every shorter length for
  the eight zero-padding widths. PLDUZ leaves the input slice below
  the zero-extended value. A normal consuming load leaves the remainder
  above the integer. The little-endian forms reverse the byte order
  and retain the order of bits within each byte.
  Lean checks the big-endian bound, signed conversion range, padding,
  zero width and shortage responses. For fitting signed or unsigned
  values up to 257 bits, decoding the modeled 33-byte load response
  yields the original value in either order with the alignment above.
  PLDUZ agrees with explicit right padding. AnTT checks
  dynamic limits, zero-fill width and the little-endian source index.
  Compiled loop execution, response packing, argument projection and
  native stack order remain replay checks using whole ordinary slices.

* D6 loads a slice with a fixed length. D718–D71B read the length from
  the stack and D71C–D71F carry a byte. The [load replay](check/load_cases.py)
  tests all widths 0 through 1,023 for dynamic loads and 1 through 256 for
  fixed loads. There are 19,132 distinct requests per version, including
  truncated instructions, missing or invalid operands, length boundaries
  and gas thresholds. A successful load returns the selected bits with
  zero references below the remainder, which keeps every reference.
  Preloading omits the remainder. On insufficient data, a quiet load
  restores the input and returns zero. A quiet preload returns only zero.
  Lean proves these projections, equivalence of valid fixed and dynamic
  lengths, and error priority. The consuming load agrees with splitting
  by the requested bit length and zero references, even on shortage.
  Successive loads select adjacent fields. Dropping a known prefix and
  reading a fitting integer recovers its value under the alignment and
  width bounds above. AnTT checks the fixed width and number of
  returned slices. Replay checks instruction decoding, stack assembly
  and gas against both native clients using whole ordinary slices.

* D4 consumes the first reference and returns the child below the
  remaining slice. D748 and D74C–D74F fetch just the selected child.
  D760–D762 count leading equal bits and return the count below the
  remaining slice. The [read replay](check/read_cases.py) uses distinct
  child bytes A0 through A3 so a wrong slot changes the observed cell.
  Each version has 4,451 distinct requests including empty and full
  slices, missing or null operands, invalid selectors, depleted
  references, runs up to 1,023 bits and gas boundaries.
  Lean proves that the count stops at the first change and that the
  run and suffix reconstruct the input. It also checks reference bounds,
  consumption, selector equivalence and exception priority. The run
  is maximal, stops before a different bit and composes across fragments.
  Given an ordered list of children, resolving the returned slot and
  advancing by the reported cursor consumes exactly the requested prefix
  or fails on exhaustion. An indexed lookup on the remainder selects
  the original child at the combined offset. AnTT checks
  the reference fault and a single counting step. Iteration, decoding,
  the correspondence between slot and cell, and stack assembly are
  checked by replay. The data cells here are ordinary, with whole
  input slices and zero to four leaf children.

* D726 and D727 take a prefix from the stack. D728–D72F encode
  it in the instruction. The [prefix replay](check/begins_cases.py)
  checks 9,116 distinct requests per version. It covers zero-length
  prefixes, references on either operand, truncated instructions,
  missing or null operands, gas boundaries and inline padding.
  A match consumes only bits. A quiet mismatch returns the original
  slice and zero. A strict mismatch raises code 9. A truncated inline
  field raises code 6 before operand checks.
* [Lean](check/vm/Machine.lean) proves that a successful strict check
  splits the data into the requested prefix and the remaining bits,
  that removing a marker and zero padding recovers the original prefix,
  and that both forms agree for such encodings. Every complete binary
  field is all zero or has a rightmost marker followed by zero padding.
  Any list of strict prefix checks succeeds with a given remainder iff
  concatenating those prefixes and the remainder gives the input.
  A fitting integer can then be read from that remainder with the
  same value as a direct read. AnTT verifies the inline
  width and bit advance, reusing the comparison and fault contracts.
  Native replay checks the opcode mapping, complete stack with ordinary
  cell hashes, gas and commit flag. Header decoding and the Rattle scan
  for the last marker rely on replay. Input slices start at zero, with
  repeated references to one empty child. Nonzero initial offsets,
  heterogeneous children and exotic input cells remain open.

* D720–D724, D730–D734 and D736–D737 select half-open bit and
  reference intervals, including empty intervals. A bit-only suffix
  retains an empty reference interval at the end of the input. SPLITQ
  returns the original slice and zero on shortage. Its success result
  is the prefix, the remainder and minus one.
  [Lean](check/vm/Machine.lean) proves containment, the suffix anchor,
  adjacency, conservation, substring composition, shortage behavior
  and selected operand fault priorities. For any valid initial span, a
  sequence of decoded cuts computes the same contents and success or
  failure as direct list operations. Each successful path reduces to one
  substring relative to its original span. In paired strict operations
  both axes must succeed. A split follows the remainder and reports both
  frames. The proof includes arbitrary child lists and nonzero offsets.
  It starts after operand decoding and does not model gas or general
  stack effects of a program. AnTT checks the two endpoints
  and the capacity sum on each axis. The opcode mapping, stack decoding,
  linking the precondition to the call and serializing the result rely
  on [replay](check/window_cases.py).
* Each version has 11,260 rows and 10,954 distinct native requests.
  Missing tags can encode the same shorter stack. The model predicts the
  cell hash from independent ordinary-cell descriptors, bits and empty
  child hashes. Native clients must agree on the complete JSON result.
  Lean and Rattle must agree on every row and match the native exit,
  gas, commit and full stack, including both positions of each cut.
  Inputs start at zero with up to 1,023 bits and four references to the
  same empty child. General initial offsets and exotic cells remain open
  for native replay.
* The elector VM and the Rust build at c696d0a3 each disagreed with the
  model on 88 D722 rows per version. [RTOS #344](https://github.com/tosnetwork/rtos/pull/344)
  fixes the anchor. The window comparison requires the pinned build
  below for all twelve operations, with zero differences allowed.
  The previous VM stays pinned for the earlier corpora.

* D741–D743 and D745–D747 check bits, references or both. D749–D74B
  report the remaining counts in stack order. A standalone reference
  request can range up to 1,023. The combined check reads references
  first and caps that argument at four. Quiet checks suppress only the
  capacity fault. The [capacity oracle](check/vm/Capacity.lean) and
  Rattle replay use 3,894 cases per version, or 7,788 calls per client.
  Cases cover missing operands, nulls, negative and excessive requests,
  exact capacity, gas thresholds and unequal bit and reference counts.
  Lean proves the range, capacity, shortage and quiet rules, output
  order and selected fault priorities. AnTT checks the two resource
  comparisons and fault selection. Operand decoding and residual stack
  behavior outside the isolated input frames remain outside these proofs.

* C700–C705 and C708–C713 compare the data bits of ordinary cell
  slices, test emptiness and count runs of equal leading or trailing
  bits. [Slice fixtures](check/slice_cases.py) cover all bit strings up to
  length four, longer patterns up to 1,023 bits, zero through four
  references, nulls, underflow and gas boundaries. Each client runs
  35,932 cases per version, 71,864 calls in total. Compare the complete
  native objects, plus exit, gas, commit and stack against both models.
  Only emptiness tests inspect the reference count. No slice offset,
  exotic cell loading or general cell representation proof is implied.
  Lean relates proper and ordinary prefix and suffix operations to
  concatenation. Comparison cancels a common prefix, compares the first
  differing bit and orders a proper prefix before its extension.
  Equal-length binary data compare in unsigned big-endian order.
  The four count operations agree with maximal runs on the data or its
  reversal. None of these operations inspect the reference count.
  AnTT checks length and equality gating and the three emptiness tests.
  The compiled bit scans and client stack handling remain replay checks.

* The production C++ table dumper must reproduce [the four-column
  registry](check/vm/ranges.tsv). Its second column is the assigned bit.
  [The Rust checker](check/vm/table.rs) compiles the actual engine lookup
  and generated table, verifies the gap-free partition and tests each of
  16,777,216 prefixes. It compares the complete table with the same registry.
* At each version, the native runner extracts the actual code bytes
  from the generated single-cell inputs below 0x70. Their set must
  equal the registry expansion for all assigned 8- and 16-bit stack
  instructions plus ten selected encodings in each of the eight
  24-bit intervals. This gives 7,544 distinct encodings, including
  232 for null and tuple operations. It does not establish coverage
  of every operand state or every 24-bit immediate.
* For each interval the executable checks lengths 1, 8, 16 and 24 at
  versions 16 and 17 and the preceding version of the gate, saturated at
  zero. The starting prefix is truncated to that length, padded on the
  right with zeros, then looked up again. One bit from 0xa00000 therefore
  chooses 0x800000 and costs 26 gas, even though ADD costs 18.
  The 9,072 observations include repeated controls. C++ supplies
  the table. Lean, Rattle and Rust independently evaluate these gates.
  An unassigned or disabled range costs 10. An enabled one charges
  10 plus the registered width even on truncation.
* [Lean](check/vm/Machine.lean) proves the guard and short instruction rule,
  then models the stack and implicit return of one ADD or MUL with
  unsigned 16-bit operands, a missing operand or a null. The numerical
  model uses naturals and assumes representability. The AnTT contracts
  check charges, outcomes and u32 arithmetic on u16 inputs. Depth and
  type classification in the Rattle driver is tested. Code 14 in the
  model maps to exit -14. Exception dispatch costs 50 extra and implicit
  return costs 5. The driver checks 96 rows against both native engines
  at each of versions 16 and 17. It compares the complete native effects
  and checks the code, stack, charge and commit decision against the models.
* The 62 one-byte encodings from 00 through 3f (excluding the two-byte
  prefixes 10 and 11) cover NOP, SWAP, XCHG, DUP, OVER, PUSH, DROP, NIP
  and POP. Slot zero denotes the top. POP writes the old top to the
  selected slot before removing the top. Lean proves every output slot
  has a valid source given sufficient depth, exchange is an involution,
  dropping the copy preserves all source positions, and success requires
  and suffices to have enough depth and gas. Rattle proves the width,
  underflow and slot functions against AnTT. Width is used only on success.
  The driver decodes and iterates outside these contracts. Compare every
  output slot using distinct integers as position tags at depths 0 to 17
  and eight gas limits (8,928 rows, 17,856 calls per client over v16/v17).
  This does not prove representation or aliasing of arbitrary stack values.
* Another 29 assigned intervals cover the extended XCHG and PUSH/POP
  encodings, two- and three-register combinations, fixed block operations,
  rotations, reversals, TUCK and BLKDROP2. The Lean plan composes
  exchanges, copies and pops. It traces each output position backwards
  and proves that every successful composition refers only to existing
  input slots. Underflow discards intermediate values. The Rattle driver
  applies the permutations forwards, using checked exchange indices
  and the proved meter for base costs 18, 26 or 34. Host vector operations
  and the mapping from immediate fields to permutations are tested.
  Invalid XCHG combinations throw code 6 before checking depth. The
  plan is specified only for the listed encodings and valid field widths.
* For single and compound shuffles, Lean also executes the same plan
  on arbitrary lists. It reads and writes actual elements, including
  duplicates. Forward execution agrees in both directions with selecting
  the source positions in the original list. Plans agree on all inputs
  of a given depth exactly when they agree on ascending position tags.
  An admitted plan leaves any appended stack tail untouched.
* The least input depth is computed backwards from the required outputs,
  accounting for each push and pop. The isolated instruction charge
  applies once per opcode. Successful plans need five additional gas
  units for the return. Failed plans need 50 for the exception. Exhaustion
  and rejection expose no intermediate stack. The proofs start with
  the decoded plan and do not establish its translation from bytecode,
  physical object identity or the cost of surrounding instructions.
* Of 19,086 new rows, 19,083 run on each native client at both versions.
  The interface in test/conformance/ref/harness-vm.cpp limits initial
  stacks to 255 items. Success with slot 255 for long XCHG, PUSH and
  POP at depth 256 is model-only. The rows exercise all assigned one-byte
  immediate values and selected 12-bit combinations, with targeted depth
  and gas boundaries. They do not exhaust register triples at every depth.
* The 11 dynamic stack intervals 60–65 and 67–6b cover PICK, ROLL,
  ROLLREV, BLKSWX, REVX, DROPX, XCHGX, DEPTH, CHKDEPTH, ONLYTOPX
  and ONLYX. At most 255 input slots include the operands. Successful
  operations in this domain have no variable surcharge. Data slots are
  tagged with their original positions. DEPTH synthesizes a fresh value
  equal to the data depth. The Lean model computes output slots directly.
  It proves the source bound (with the DEPTH exception), the inverse
  slot relation for ROLL and ROLLREV, and the success criterion.
  A second Lean model moves arbitrary list values by cutting and joining
  sublists. Every successful output agrees with resolving the source
  positions against the original inputs and supplying the depth element.
  Rolling either way and back restores the input. Exchanging blocks and
  then swapping the lengths, reversing a window twice and exchanging the
  same two slots twice also restore it. PICK and DROPX agree with a single
  push and a repeated top pop on the concrete shuffle model.
  The fault and gas results use the existing isolated projection.
  Rattle instead moves the tags. Its contracts check operand classification,
  the two-term depth check and metering. The driver selects operands and
  implements the permutations outside these contracts.
* The 2,694 dynamic cases each run on both engines at both versions.
  They include empty and partial inputs, type and range precedence,
  the maximum small operand, stack limits and gas boundaries. Values
  2147483646 and 2147483647 in the replay protocol encode a null and
  minus one. The native requests carry these actual values. The model
  leaves native stack representations, NaNs and variable surcharges
  above 255 items outside these proofs.
* PUSHNULL, ISNULL and the assigned 6f intervals add 34 body models.
  The [fixture generator](check/tuple_cases.py) supplies 3,884 distinct
  native requests per version. Cases include every immediate encoding,
  selected variable lengths through 255 and the invalid 256, quiet null
  updates, wrong operand types, empty input and selected gas boundaries.
  TUPLE 0 succeeds on empty input and returns an empty tuple. The two
  native clients each execute 7,768 requests. Compare exit, gas, commit
  and the bottom-first stack including tuple boundaries. Native clients
  must also agree on all remaining reported effects.
* Tuples use index tags, 777 for a replacement, and regular trees of
  arity two or four for nested reads. The replay protocol represents
  null, minus one, open and close with 1000 through 1003. These cannot
  occur as ordinary integer results in this profile. The two single-byte
  opcodes use tags 256 and 257, other operations use the second byte.
  Shape codes 0 through 5 denote the ordinary case, null, an integer
  instead of a tuple, no input, null replacement and null on null.
  The variable argument follows the tuple and any replacement.
* Lean checks packing, strict replacement, quiet reads and updates.
  For finite lists of tagged values, writing null beyond the end
  preserves the list. A later non-null write can fill the gap.
  Quiet reads return the latest write at each index, or the original
  value when no write selected it. Updates to distinct indices commute.
  The final length fits a supplied cap exactly when the original length
  fits and all non-null writes address indices below that cap.
* For INDEX2 and INDEX3 the Lean model follows the decoded indices
  through a regular tree and recovers the selected leaf, or an index
  error when any digit exceeds the available positions. Leaf codes
  distinguish paths at the same depth and stay below 64. The gas model
  identifies exhaustion at entry, element charging, return or exception
  delivery. AnTT checks the extension width and metering with an extra
  per-element charge.
  The drivers determine which operation applies, how much extra gas it
  requests and what values it returns. These selections are tested,
  including the case where charging the tuple already exhausts gas.
  The proofs leave irregular nesting, native sharing, reference counts
  and arbitrary TVM value types open.
* Integer literals cover 70–7f, 80, 81, 82, 83, 83ff, 84 and 85.
  The [literal runner](check/literal_cases.py) exercises every short,
  signed byte, signed two-byte and power immediate, including NaN.
  For 82, it covers every valid length and three-bit prefix with
  all-zero, all-one and counting tails, plus a one-byte truncation.
  The last length class can overflow the signed 257-bit range (code 4).
  Truncation and the unassigned 82f8–82ff prefixes produce code 6.
  Short gas budgets exercise charging for the instruction, implicit
  return and exception. The 13-bit prefix costs 23 before the implicit
  return, independently of its payload length.
* Each native engine executes 72,431 literal inputs at each of versions
  16 and 17. The initial stack has one sentinel. Successful execution
  preserves it and adds one value. Lean uses mathematical integers,
  Rattle emits 33 signed big-endian bytes or an empty sequence for NaN.
  The runner compares the entire native responses and checks stack,
  exit, gas and commit against the models. Lean proves the signed range
  and inverse for the half-modulus rule, the short nibble formula,
  the push bound and two metering results. AnTT checks the padding byte,
  the long-prefix fault classifier and metering. Lean reconstructs
  the 33-byte signed interpretation, including short and two-byte
  values, long payloads and powers. For long literals it proves the
  header fault rule for arbitrary byte payloads, including length
  mismatch and overflow. It also checks the NaN power encoding.
  Input framing, compiled byte writes and full execution still rely
  on replay.
* A0–A8 and B7A0–B7A8 cover ADD, SUB, SUBR, NEGATE, INC, DEC, ADDINT,
  MULINT and MUL with normal and quiet behavior. The
  [arithmetic runner](check/arithmetic_cases.py) uses exact arity on
  successful inputs. It checks missing operands, nulls, all 256 signed
  immediate encodings and NaN on either or both inputs. At budget 1,000
  PUSHNAN costs 26, PUSHNAN followed by SWAP costs 44, and pushing two
  NaNs costs 52. Quiet overflow produces NaN. The normal form
  raises code 4. Quiet forms still report underflow and type errors.
  Each engine runs 14,080 arithmetic rows per version with signed extrema,
  carries, 128-bit products and gas boundaries. Arbitrary surrounding
  stack frames are outside this matrix.
* B8–C5 and B7B8–B7C3 add 33,374 comparison rows per version. SGN
  compares against zero. CMP returns the sign of the difference. The
  six predicates use −1 for true and 0 for false. All signed byte
  immediates are checked below, at and above equality. ISNAN consumes
  the operand and CHKNAN preserves every valid integer. Null and missing
  operands still raise errors for quiet instructions. These comparisons and
  the arithmetic cases account for 47,454 rows per version.
* B0–B5 and B600–B603, plus their quiet variants, add 65,548 rows per
  version. AND, OR, XOR and NOT use signed 257-bit words. FITS and UFITS
  check all 256 immediate widths. FITSX and UFITSX pop a width from
  0 through 1,023. An invalid width raises code 5 even on the quiet path,
  before reading the lower operand. A valid width that is too small
  produces code 4 or a quiet NaN. Zero fits zero bits. BITSIZE and
  UBITSIZE return zero for zero. UBITSIZE rejects negative integers with
  code 5 or quiet NaN. The size and shift cases also check that a null
  operand wins over its ignored numeric payload.
* AA–AE and B7AA–B7AE add left and right shifts and POW2. Immediate
  distances cover 1 through 256. Stack operands cover all distances
  from 0 through 1,023, out-of-range inputs and NaN. Non-quiet invalid
  distances take precedence over a null lower operand. Quiet shifts
  still check the lower type. Right shifts use floor division.
* There is a counterexample to unbounded multiplication in versions
  16 and 17. At distance 259 zero still shifts to zero. For each
  distance from 260 through 1,023 both clients return exit 4 for
  LSHIFT and NaN for QLSHIFT on zero. The native storage check counts
  one word plus one per 52 shift bits against a five-word limit.
  The test keeps all 1,528 exceptional rows per version. Lean proves
  the zero result for the mathematical operation separately from the
  observed rule, and cancellation before checking bounds. AnTT checks
  the width and range decisions. Lean relates each selected bit to a
  520-bit shift and proves the signed result by multiplication or floor
  division. A source beyond bit 519 reads the sign byte. For every
  nonzero input, shifting left increases the signed width by exactly
  the distance. For zero the model keeps the observed 260 cutoff.
* B608–B60B and B7B608–B7B60B add 1,402 rows per version. MINMAX
  returns the smaller then larger operand. A quiet NaN input produces
  two NaNs. ABS rejects the minimum signed value or returns a quiet NaN.
  Lean connects both extrema selectors to the signed byte comparison
  and proves that byte 32 of the absolute value is zero exactly when
  the input exceeds the signed minimum.
  AnTT checks operand selection given the comparison result.
  The combined runner requires 174,466 rows per version and 348,932
  calls per client. Some null rows differ only in the model payload
  and produce identical native requests.
* Lean checks four bit-vector identities, both zero-width tests, rejection
  of negative unsigned inputs and dynamic width error precedence. AnTT
  checks width acceptance and the invalid size status. Lean reconstructs
  the last set bit after XOR with the sign byte. The resulting count
  agrees with the logarithmic width, including zero and minus one.
  It proves the signed and unsigned fit decisions for every width and
  the two-byte dynamic bound for ordinary operands. Each of the 520
  bit positions in the bytewise logic agrees with the corresponding bit
  of a sign-extended 257-bit result.
* Lean proves sign reversal, equality and order, complementary predicates,
  immediate correspondence, NaN detection and valid CHKNAN identity.
  Rattle scans low bytes first, then compares the sign bytes in reverse
  order. AnTT checks the per-byte decision and predicate selector.
  Lean reconstructs that traversal and relates driver selectors 24–35
  to the comparison model for every ordinary signed input and byte
  immediate. These proofs concern mathematical reconstructions of
  the selections, scan and shifts. Compiled loop behavior, byte writes,
  stack parsing, gas and native execution still rely on replay.
* Lean evaluates mathematical integers and proves the range decision,
  quiet output, reversed subtraction, cancellation before checking the
  result and binary underflow precedence. Rattle uses 65 little-endian
  two's complement bytes, enough to contain a product of two signed
  257-bit values. AnTT checks a byte multiply-accumulate with carry and
  the overflow status selector. Lean also models the low-byte-first
  traversal as recursion over the shrinking destination. Each multiply
  row consumes one digit of the multiplier, then the next row keeps the
  first byte and restarts at the low end of the other operand. The
  discarded carry contributes a multiple of the destination modulus.
  For driver operations 0 through 8 with ordinary signed 257-bit operands
  and byte immediates, `Machine.Arithmetic.observed` relates this
  reconstruction to `Arithmetic.step` before metering. It includes
  quiet overflow, sign extension, signed readback, and the check for
  identical high bytes all zero or all 255. The multiplication bound
  includes the exact product of two minimum values. Stack tags,
  metering, and the actual Rattle and native loops still rely on replay
  for end-to-end correspondence. The recursive Lean definition does
  not extract or verify compiled loop bodies.
* Both engines run both frozen VM corpora through the TOS runner, requiring
  171,253 and 10,290 matches per engine without skips. These suites can
  overlap. The gate checks file digests. The VM source and registry are
  unchanged across the reviewed transaction revisions. Fixed binary tests
  are distinct from the source-level main lookup check.

## Snapshots across calls and jumps

The checkpoint replay executes 64 programs at version 16 and again at
17. Each program loads distinct one-byte cells into c4 and c5, optionally
executes COMMIT, then calls or jumps to a short continuation. The target
replaces c4, optionally commits again, replaces c5 and exits by implicit
return, RET, RETALT or THROW 16. A resumed caller pushes 7 or throws.
Gas limits include zero, 400 and one below, exactly at and one above
each cumulative charge, including the exception charge. This gives
2,576 distinct requests per version and 5,152 calls per client.

For example, with both commits, CALLX, implicit return and the push
suffix, a limit of 237 fails on the second COMMIT at 238 gas. Cells
1 and 2 survive. At 238 the next write runs out of gas and the saved
roots are 3 and 2. A limit of 291 still preserves this pair. At 292 the
implicit return succeeds and publishes cells 3 and 4. The comparator
checks both native root hashes, commitment, exit, stack and charged gas.

`Machine.Checkpoint` proves composition for any funded event prefix,
retention of the latest paid snapshot, publication on normal and
alternate returns, rollback on failure and the effect of the first
unpaid event regardless of the remaining suffix. The projected charge
formula bounds all 64 complete paths by 366 gas. Four Rattle contracts
cover saving and selecting each slot, resumption and funded status.
The program translation, charge schedule and cell-marker correspondence
are checked on these fixtures. They assume zero credit, an empty initial
stack, default return and exception continuations and ordinary leaves.
Nested calls, handlers, arbitrary graphs and transaction action validation
remain outside this projection.

### Two commits with both registers changed

[Checkpoint.DoubleCommit.boundary](check/vm/Machine.lean) relates a
failed execution to the cost of reaching its only save event. Paying
for that event publishes the live pair at the save, even if a later
charge fails. An earlier exhaustion preserves the previous pair.

[Checkpoint.DoubleCommit.projected](check/vm/Machine.lean) applies this
rule to a program that saves two roots, replaces both in either order,
attempts another commit and raises an exception. Budgets below 114
leave no snapshot. The new pair is visible exactly when the second
commit is valid and the budget reaches 228. All other funded first
commits leave the first pair visible. These constants apply to this
event list. The second commit's validity is a parameter. The proof
does not derive cell admissibility or the charges from the decoder.

### Repeated commits and the last saved pair

[LastPaid.maximal](check/vm/Machine.lean) characterizes the longest
affordable event prefix when the starting charge fits. On failure the
visible pair comes from the last paid save, or from the initial snapshot
when no save was paid. A later unpaid event cannot change either slot.

The repeated-commit program writes two ordinary leaves, replaces them in
either order, then throws 16. It executes i, j and k consecutive commits
after the initial writes, the first replacement and the second replacement
respectively. [Closed.publication](check/vm/Machine.lean) proves the
following rule for arbitrary natural budgets and repetition counts.
Use the first matching row, starting at the top.

| Condition | Minimum budget | Visible snapshot |
| --- | ---: | --- |
| k > 0 | 202 + 26(i + j) | Both replacements |
| j > 0 | 158 + 26i | Only the first replacement |
| i > 0 | 114 | Initial writes |
| Otherwise | 0 | No saved pair |

[Packet.accepted](check/vm/Machine.lean) characterizes the exact
five-cell encoding used here. The four leaves carry one-byte labels.
The root code uses 14 + 2(i + j + k) bytes, so at most 56 commits fit
in its 127 whole bytes. The two write orders give 65,018 distinct
encodings. Packet.domain proves that decoding succeeds exactly on
these encodings and yields the corresponding event list. Packet.roots
then gives the visible pair from a successful byte-level model run.
This decoder covers the specified layout only. Other encodings of
the same semantics and general native decoding remain separate work.

These costs assume zero credit and the specified event prices. Native
code size and depth limits still apply. [Round 12](check/commit_cases.py)
uses 0, 1, 2, 7 and 14 for each count and tests each cumulative charge
at the boundary and one unit on either side. The Lean driver parses
the same packet bytes supplied to both engines, checks the recovered
plan against the row and evaluates 18,300 projections. Full replay checks the status, steps, charge,
stack, commit flag and both roots against 36,600 responses per native
engine across versions 16 and 17. These additional observations use
Lean and the two engines. The existing 2,576 call and jump projections
retain their Rattle comparison.

For a fixed decoded trace and initial state, `Checkpoint.Meter` proves
that every natural gas budget has a unique representative among zero
and the cumulative charges. It preserves step count, status, gas used,
saved root labels and stack. The final 50 units are the exception
surcharge, not another instruction. A failed charge includes the
out-of-gas step. A packet has exactly 11 + i + j + k strictly increasing
representatives, at most 67. The driver replays the representative and
checks its budget and step count against independent boundary arithmetic.
The reduction is a model theorem. Native observations cover sampled
budgets and do not establish native equivalence between samples.

## Nested exception scopes

[Nested TRY](check/nested_cases.py) uses a protected fragment followed
by two, three or four handler frames. The two innermost bodies use short
PUSHCONT and further layers use the long encoding. Every fragment either
pushes its own marker and returns or throws its own code. Across 672
programs this covers a successful body, a local catch, a handler throwing
to the next scope and a fault in the resumed suffix. The initial two
integers expose stack replacement. The checks cover zero, 1,000 and one
below, at and above each cumulative charge. Each client runs 47,364
distinct cases per version, or 94,728 total.

At depth two, mask 11, the original throw and two rethrows reach
THROW 14. With 352 gas the native code is +14 with stack [0]. With
351 the VM exhausts gas and returns -14 with stack [352]. The compact
trace uses 14 for both and the comparator uses the charged gas to
distinguish them. The two native exits are checked separately.

`Machine.Nested` proves composition, stack reset, bypass, rethrow
through an arbitrary handler chain, the first unpaid charge and an
upper bound of 76 plus 222 gas per frame in this fragment language.
The four mapped decisions cover the continuation charge, dispatch,
exit and final return or exception fee. The bounded native checks
exercise byte encoding, projection and control transfer. They assume
ordinary TRY with no captured arguments or register changes. General
continuations, nested TRYARGS and arbitrary handler bodies remain open.

## External-message gas credit

[Gas credit cases](check/credit_cases.py) start with zero purchased
limit, positive credit no greater than the cap and two consecutive
operations chosen from ACCEPT, SETGASLIMIT and COMMIT. The suffix
reads GASCONSUMED then returns, or throws 16. The two operation slots
use 0 for ACCEPT, 1 for COMMIT and n+2 for a request of n gas.
The replay covers 13,824 distinct rows per version, or 27,648 calls
per client. It checks budgets around both instructions, the suffix
and the return and exception fees. The tested cap equals the initial
credit or 10,000.

For COMMIT followed by SETGASLIMIT, the cumulative charge is 52.
With 128 credit and a cap of 10,000, requesting 51 fails immediately
and keeps the credit. Requesting 52 replaces the total budget and
clears credit. The next instruction then exhausts gas at 78. Both
programs retain the explicit commit. Two COMMITs and a normal return
can publish VM state while credit remains outstanding.

The Lean model proves funding and rejection conditions, composition,
budget bounds, charge accounting, suffix independence after exhaustion
and credit preservation or clearing over arbitrary lists of these three
operations. Four Rattle decisions cover the proposed limit, ability
to pay, remaining credit and snapshot. Both models report credit and
budget to the independent comparator. The native VM receipts expose
only the exit, gas, stack and commitment for comparison with those
models. They do not expose final credit or transaction acceptance.
A VM commit alone does not imply external-message acceptance.
The projection excludes early termination on acceptance, arbitrary
integer encodings, account charging and transaction settlement.

### Compiled gas-state excerpts

[Credit replay](check/credit_native.py) also checks the five gas fields
behind the VM receipts. The harness reads six pinned source files at
f076bc6d and 8db0f1bb and compiles the gas constructors, exact consumed
gas accessors, debit and limit updates, the SETGASLIMIT guard and the
ACCEPT update. It supplies the decoded requests and charge schedule
for the same 13,824 programs. Each engine runs the field check once
per program because these source fragments have no version selector.

Each result gives outstanding credit, purchased limit, total gas base,
signed remaining gas and cumulative gas use. At a budget of 52 the
next 26-gas operation leaves -26 remaining, even though the amount
charged is 78. The comparator requires every field in order. Six
temporary source edits alter credit clearing, rebasing or equality at
the cumulative limit. Each must cause its exact first counterexample,
and the restored source must agree on every row.

The twelve additional `Machine.Credit` facts model the signed updates
with Lean integers. For arbitrary lists of the three control operations,
`meterTrace` relates fields and termination to the natural-number model
when the initial budget is at most the cap. The range proofs use a cap
of at most 10,000 and charges of at most 50. The source-to-equation
translation is reviewed manually. These checks omit logging, instruction
loading, stack decoding, early exit on acceptance and the transaction
executor. They do not establish compiled-client equivalence.

## Nested REPEAT and REPEATBRK

[Two-loop programs](check/repeat_cases.py) combine REPEAT and REPEATBRK
at each layer. The inner body increments a value, returns through c1,
throws 11 or increments before returning through c1. The outer body
adds one after the inner loop. The caller pushes 9 on resumption. The
nearest active break handler determines which increments and suffixes
execute. For two outer visits and one inner increment before RETALT,
the result starting at 42 is 46 with an inner handler, or 43 if only
the outer handler is active. With neither, exit 1 omits the caller's 9.

Each version uses 14,454 distinct rows. Inner counts are 0, 1, 2, 5 and
10. Outer counts are 0, 1, 2, 5, 32 and 2³¹−1. The replay checks all
charge boundaries through 4,096 on the short counts up to two, the
early boundaries through 180 for larger counts and budgets 0 and 4,096.
Native clients each execute 28,908 programs.

`Machine.RepeatPair` proves that each projected outer visit costs at
least 77 gas and that the first unpaid charge determines the result
regardless of the remaining suffix. For every count the complete
projected result agrees with a trace limited to one visit beyond the
affordable bound. The replay thus needs at most 54 visits. Four Rattle
contracts check routing, the inner increment count, outer visits and
funded exit. Bytecode selection and the translation to that trace
remain differential checks. The programs omit END variants, captured
registers, depths beyond two and arbitrary bodies.

## Reproduce

In the [elector environment](ELECTOR.md) also build
`ninja -C "$BUILD" test-vm-opcode-table`. Use the same build as
TRANSFER_CLI. For native slice operations build the conformance example in an
RTOS checkout at 8db0f1bb66b7f867266a2f994a56fef40ca97a48 with
`CC=clang CXX=clang++ cargo build --release --locked -p rtos_vm --example conformance`.
Place the reviewed executable at
`$LEANTOS_MAIN_TOOLS/ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9/conformance`.
The expected SHA-256 is
`2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991`.
As for the other native pins, a different build requires separate review.
Run

```sh
python3 check/vm/inventory.py | cmp - check/vm/coverage.tsv
check/antt.sh tvm
bazel build --define checked=off //tvm //tvm_replay
check/tvm-negative.sh
python3 check/round12.py --main
```

Version equality, truncation, exact gas and selected instruction bodies mutants must fail.
The table does not certify instruction bodies, signed 257-bit bounds,
arbitrary continuations, general exception handlers, cell operations,
variable gas or general multi-instruction rollback. The checkpoint model
above covers one call or jump. General execution remains open.
The decision maps cover the current public TVM contracts. They leave
composition of the replay driver and native equivalence open.

## Public fixtures and historical differences

The [profile table](check/vm/profiles.tsv) counts individual opcode
intervals, once per version. Unlike family totals, the rows are disjoint.
The [profile checker](check/vm_profiles.py) checks each target against
its encoded bytes, the table width and the minimum protocol version.
It compares the original and current native pairs on the same requests.
For each interval the inputs without `global_version` and the four
decoded JSON results must have the same ordered transcript digest on
v16 and v17. Per-row totals classify the original C++ exit as a return
(0 or 1), exhaustion (-14) or another exception.

### The 59 public fixture intervals

| Family | Intervals | Rows per version | Return | Exhaustion | Other exception |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seed and digest operations | 10 | 3,298 | 1,584 | 1,484 | 230 |
| Public signatures and points | 18 | 5,248 | 934 | 1,814 | 2,500 |
| BLS operations | 24 | 770 | 164 | 522 | 84 |
| PQ verification and Poseidon2 | 7 | 126 | 28 | 84 | 14 |

A normal return includes verification results of false. Exhaustion can
occur during setup. The four drivers check the public fixtures with the
Lean and Rattle projections before the current pair repeats the native
observations. These 18,884 executions per client across both versions
check API behavior. They do not prove the underlying primitives, arbitrary
batch sizes or all possible inputs.

### Seed updates with variable tuple lengths

[SeedContext.lean](check/vm/SeedContext.lean) checks RANDU256, RAND,
SETRAND and ADDRAND followed by GETPARAM 6 and an implicit return.
The inner tuple at c7[0] has length `n` and already contains slot 6.
The outer tuple has length `m`. Updating slot 6 preserves both lengths
and all other slots. The readback proof relates the resulting stack
to the returned words. For RAND, an arithmetic right shift by 256
agrees with rounding the scaled signed product down, including for
negative bounds.

Success costs `26 + n + m + 26 + 5` gas. The two 26-unit charges pay
for the seed instruction and the readback. An operand error instead
costs 26 plus the 50-unit exception charge. For every budget the model
reports the cumulative charge at the first unpaid step, or the total
if all steps are paid. The original selector model uses `n = 18` and
`m = 1`. For a valid operation, increasing the inner length to 19
changes success to exhaustion precisely at a budget of 76. At 44,
the shorter tuple reaches the outer charge and the longer one stops
on the inner charge. Both report 45.

The first 17 declarations assume a decoded context, finite integer inputs
or the indicated operand errors, and externally supplied digest words.
They cover this instruction sequence and its projected results.
They leave primitive implementations, malformed contexts and transient
state during exceptions outside the proof.

### SETRAND on short parameter tuples

The 17 declarations under `SeedContext.Writes` cover one or more
SETRAND instructions with valid unsigned 256-bit operands. The first
write extends the inner tuple from length `n` to `max(7,n)` and fills
any gap before slot 6 with nulls. Later writes replace the same slot.
All other existing entries and the outer tuple length `m` are preserved.

For `k` writes followed by GETPARAM 6 or PUSH c7 and an implicit
return, the exact gas threshold is `k * (26 + max(7,n) + m) + 31`.
Each write charges for the opcode, the resulting inner tuple, and
then the outer tuple. If the budget runs out, the report includes
the first unpaid charge. For tuple lengths at most 255 the tight
upper bound is `536*k + 31`. A funded read returns the last operand
or the entire updated context, depending on the final instruction.

The model assumes a nonempty outer tuple whose first entry is a tuple.
It takes a decoded operand sequence and makes no claim about the
transient control register during exhaustion or the available space
for an arbitrary sequence in one code cell.

### HASHEXT operand batches

The F904 interval still has 914 public examples per version. The
`DigestInput.Extended` proofs recover their meter and cover arbitrary
decoded batches of slices and builders. With selector and count decoded,
the count must leave one extra slot for an append destination when used.
The normal order reads from the bottom of the operand segment. The
reverse order reads from the top. References contribute no input bits.

The instruction costs 34 gas before reading operands. At each valid
prefix of length `k` and bit count `b`, cumulative body gas equals
`k + floor(floor(b/8)/r)`. The divisors for IDs 0 through 4 are 33,
16, 19, 11 and 6. A bad operand stops the scan before its own charge.
Alignment is checked on the concatenation, before destination type and
space. A 256-bit result permits 767 existing builder bits and a 512-bit
result permits 511. Appending preserves builder references.

For valid operands the reverse order preserves the total body charge
but can change the first unpaid charge. With ID 4, one 48-bit part
and one empty part, a budget of 34 yields 36 or 35 gas used. The proof
takes the primitive output as a parameter. It assumes decoded control
operands and abstracts physical stack limits and allocation.

### Cell and slice digest inputs

[DigestInput.lean](check/vm/DigestInput.lean) recovers the fixed
HASHCU, HASHSU, SHA256U, SHA256C and HASHBU selector results for
every budget. HASHCU reads an existing cell. HASHSU pays 500 gas
to finalize a slice as a cell. The HASHBU fixture first executes NEWC
and STS, then reads the builder without another finalization charge.
SHA256U requires a whole number of bytes.

For SHA256C the input is a decoded path of ordinary cells. Each
entry supplies whole bytes, a partial-byte flag, a second-reference
flag and the cache observation for the load. The VM rejects cell 513
before loading it. A partial byte or a second reference instead fails
after the load and before the byte charge. At most 512 ordinary
cells of 127 bytes each fit well below the separate two MiB limit.
For a single instruction fixture, including exception handling,
the cumulative charge is at most 53,324 gas and fits in 16 bits.

A successful walk supplies exactly the concatenated bytes to the
external digest function. Splitting 33 bytes into 32 and 1 increases
the body fee from 102 to 202 for cold loads. Repeating the walk
with all cells cached saves 75 gas per previously cold cell.
The repeated program runs DUP, SHA256C, SWAP, SHA256C and an
implicit return. Both walks must be well formed. For a path of
`n` cells with `k` initially cached, the gas charged at any budget
is at most `93 + 133 * n - 75 * k`. Each cell costs at most 104 gas
on a cold visit and 29 on a cached visit. The second walk is fully
cached. The fixed cost is 93 gas.

The 16-bit bound does not extend to this program. With 512 initially
cold cells of 127 bytes each, the program charges exactly 68,189 gas.
A budget of 68,188 fails on the last five-gas return and still incurs
the entire charge. A budget of 68,189 succeeds.

### Cache state across digest calls

For ordinary byte-aligned linear chains, the model uses the entire
remaining chain as a cache key. Equal data in the current cell alone
does not imply a hit. The first visit registers a key before checking
whether the budget covers the load. If a fee is unpaid, execution
stops with the cache as of that event. Later planned visits have no
effect on that state. These rules assume the native cache identifies
two cells exactly when their full suffixes match.

`DigestInput.repeatedCharge` proves that the stateful execution and
the repeated fee plan charge the same amount at every budget, starting
from any cache. A completed first walk makes every second visit a hit.
Starting empty and preloading a suffix of `k` cells gives exactly `k`
hits on the first walk of a chain with `p` additional cells before it.
The two walks together with DUP, SWAP and return then charge at most
`93 + 133 * p + 58 * k` gas, excluding the preload.

`DigestInput.preludeFees` also covers a leading SHA256C and DROP on
a different chain. It passes the cache from this walk to the repeated
program. The same well-formedness and size conditions apply throughout.
The model leaves native cell decoding, special cells, cache identity
and the digest primitive to the caller.

### General budgets for the public fixtures

The four Lean projections have a common result rule. For fixed inputs
the fee list is independent of the supplied budget. A budget that pays
the entire list gives the projected return or exception. Otherwise the
first unpaid fee determines both the charged amount and the exhaustion
stack. Every budget in that interval gives the same observation as the
budget one unit below the unpaid cumulative charge.

`Machine.Digests.everyResult` in [Machine.lean](check/vm/Machine.lean)
proves that checking a predicate on the model results at finitely many
budgets suffices for all admitted natural-number budgets. The predicate
can inspect status, gas used and projected stack values. It cannot
depend separately on the original budget. Extension cases exclude
partial payment of the body. All four projections bound every running
fee total. The respective upper bounds are 638, 3,584, 83,584 and
23,199, within the driver word sizes. These bounds apply to sums of
the given charges. They do not cover internal primitive arithmetic.

The [Lean driver](check/vm/Meters.lean) emits representatives and both
sides of cumulative fee boundaries, filtered by the extension domain.
The [replay](check/meter_cases.py) checks the selection and compares
Lean, Rattle, both older native VMs and both main VMs. For each version
it covers 260 fixed selectors with 1,921 distinct selector and budget
pairs. They give 276 normal returns, 1,401 gas exits and 244 other
exceptions. Of these pairs, 1,847 already occur in the profile table.
The other 74 are the zero-budget digest cases. The replay checks the
native implementations only at the selected budgets. It does not
extend the model theorem to the binaries or to other primitive inputs.

### Returning through short literal continuations

`Machine.Flow` composes CALLX and JMPX frames around a terminal return.
A call saves its suffix on c0. A jump omits that suffix and keeps the earlier
return target. RETALT through the default c1 skips all remaining frames.
Each suffix tests RET, RETALT, RETBOOL, IFRET, IFNOTRET, IFRETALT or
IFNOTRET. The conditional forms use literal booleans. A fallthrough pushes 9
and pays the implicit return. A missing or null operand at the terminal test
pays for the attempted operation and the default exception path.

For arbitrary finite lists of these abstract frames, Lean relates recursive
execution to reverse traversal of saved suffixes. It accounts for the first
alternative exit, commitment, the two entry charges per frame, and the first
unpaid fee. It relates the terminal rule to the existing one-operation model
after operand setup on an empty stack. The byte round trip requires every
embedded body to fit the one-to-fifteen byte short literal form.

`check/return_chain.py` and `ReturnChain.lean` test 22 leaves, 24 possible
frames, and all 13,222 programs up to two frames. Each program runs at the
full bill and one below each cumulative cost. Twelve also run at every
budget from 0 to 300. Deduplication requires identical observations.
The original and current VM tools each replay 112,307 budgets paired with programs
per version (16 and 17), checking exit, commitment, gas and integer stack.
The representative theorem applies to the Lean schedule. The native
comparison samples these inputs only. The adapter independently composes 2,424 Rattle
step receipts for the same inputs. It identifies a saved suffix by the
second marker in the CALLX projection and substitutes the nested body.
It caps each one-step lookup at 100 gas, above the maximum single
receipt cost of 82. AnTT remains on the constituent decisions, leaving
the Python composition outside the proof. This composition does not model arbitrary
control registers, captured arguments, exception handlers or chain effects.

### Initial credit before literal returns

`Machine.Credit.dispatch` runs a list of ACCEPT, COMMIT or SETGASLIMIT
operations, then a return trace. Initial credit pays for each attempted
prefix instruction until a purchased limit replaces it. A denied change
stops before the suffix. For an accepted prefix the model deducts 26 per
instruction from the **total** budget. Exhaustion reports the absolute
charge, including the prefix, on the stack. A saved snapshot survives a
later fault. A normal or alternate exit commits with the default roots.

The proofs compose the prefix rules, including signed gas fields, with
arbitrary finite lists of the literal frames described above. For example,
with 26 to 51 initial credit and a cap of at least 52, ACCEPT followed by
COMMIT clears the credit and saves a snapshot. Reversing those instructions
saves first and exhausts gas before ACCEPT can take effect. At credit 52
or more, with credit at most the cap, the two orders agree.

[Replay](check/credit_return.py) starts at zero purchased limit. It checks
two prefix instructions and up to two frames on v16 and v17, using the
original and current VM pairs. Each build runs 55,314 distinct requests
per version. For the 13,222 literal programs it starts with ACCEPT and
COMMIT. Additional cases sweep four credit and purchase arrangements for
the twelve two-level programs, and apply the existing gas-control matrix
to four direct exits. Rattle supplies 8,092 distinct prefix probes ending
in THROW and 2,424 one-step control-flow samples. A probe charged at most
52 failed in the prefix. Otherwise the adapter discards the trailing
throw and resumes from the observed prefix state. Lean proves this
replacement in the model. AnTT checks the existing decisions and the
Python composition is tested by replay.

Native checks compare exit, gas, commitment and stack. Internal credit and
budget also agree between the two projections. They are not fields of
the native receipt. The projection omits arbitrary initial stacks, custom
exception registers, changes to the saved roots and transaction acceptance
outside VM execution.

### Public API argument and result stacks

`Machine.Digests` enumerates the exact 260 selector keys for these 59
intervals. Lean proves uniqueness, coverage of each interval by a funded
return, and correspondence between missing operands, null arguments and
their model exceptions. Underflow cases start with an empty stack.
A null below the operand segment is separate from a null argument.

The projected stack stores tags for integers, nulls, cells, slices,
builders and pairs. For registered selectors and admitted budgets,
success consumes the supplied operand segment and preserves the ordered
values below it. Failure replaces the stack with one integer, including
when exhaustion preempts an operand exception. The proof permits any
prefix whose total input height stays within 255, except for the empty
underflow fixtures. No successful call increases depth by more than two.
A full input and the zero-operand seed query attain the bound of 257.

[Stack replay](check/api_stack.py) checks the selector and budget lists
against the [Lean driver](check/vm/ProfileStack.lean). For each version,
336 missing-operand rows reuse the empty inputs, 1,585 rows put a null
and two distinct integers below the operands, and 206 more use enough
integers to reach exactly 255 input slots at the family cap. Each original
and current VM executes 4,254 requests across v16 and v17. Rattle checks
the same core selector, exit, gas and projected result metadata. Python
checks the input and output tags, renders the supplied public results
and compares full native stacks and commit decisions.

This is a contract over existing public API examples. The primitive
output values are parameters of the stack proof. It leaves arbitrary
new operand encodings, unrestricted batch sizes and native implementation
equivalence open. The separate extension pair check above covers partial
body budgets on those fourteen complete stacks.

### The 16 historical difference intervals

The original pair has 5,596 differences per version. A separate main
comparison at 4b3a6741 and dc5c1ce9 has 5,590 per version. All 16
intervals still have at least one difference. The checker requires the
original differences, the precise six restorations per version and the
remaining differences. A changed outcome requires review.

| Interval starts | First differing operation on these fixtures |
| --- | --- |
| CA, CB, CF00, CF08, CF28 | Space before conversion versus conversion before space, including integer and NaN status |
| CF19, CF1D | Quiet failure returns the original source builder or an emptied one |
| CF23 | Allocation versus exception gas check, plus the earlier missing child depth check |
| CF40, CF41 | Length range versus builder type precedence |
| D73B | Failed XLOADQ returns false alone or preserves the input cell as well |
| D766 | Highest set bit position versus population count |
| FA52, FA53, FA54, FA55 | Whole-slice address validation versus accepting a parsed prefix with trailing data |

The differences concern observed VM calls. They establish neither
on-chain reachability nor a deployment fork. The comparison source
revisions 0488cdb7 and 60298de3 retain different rules. The newer depth
check is present in RTOS 4245c036. No production rule is changed here.

## Digest and seed programs

Four Lean modules cover projections of ten dispatch intervals exercised
at versions 16 and 17. Each module has two executable guards. They
model the interpreter's observable operations with external word values
supplied as inputs. They make no claim about the external algorithms
or a complete translation of either interpreter.

| Module | Intervals | Checked behavior |
| --- | --- | --- |
| [DigestHeaders](check/vm/DigestHeaders.lean) | F90400 through F907FF | Header recovery, selector availability, charges and result layout for two byte-aligned slices |
| [SeedSequence](check/vm/SeedSequence.lean) | F810, F811, F814, F815 | Readback after each seed update, preservation of other C7 slots, charges and stopping at a refusal |
| [CellCharges](check/vm/CellCharges.lean) | F903 | Chain visits, first and repeated loads, malformed rows, depth limit and gas cutoff |
| [DigestStack](check/vm/DigestStack.lean) | F900, F901, F902, F916 | Operand types, alignment, builder capacity, stack changes and fees across successful steps and failures |

DigestHeaders uses a supplied dynamic selector and an initially empty
builder when appending. Success depends on the selector and available gas.
The model returns a layout tag. SeedSequence uses a signed eight-bit
immediate when an operand is needed and reads slot 6 after each operation.
It observes slot 3 before the final return. A failure receipt leaves
internal C7 visibility unspecified.

CellCharges uses supplied chain labels and follows each CTOS or SHA256C
with DROP. The total for fully funded loads depends on which labels are
new. An early cutoff also depends on their order. DigestStack decodes
byte-aligned programs of at most 127 bytes in a single ordinary code cell
without references, index or checksum. It assumes materialization succeeds
and represents ordered references by identifiers.

## Fixed-width slice calls

Three Lean modules cover the VM interface of sixteen instructions at
versions 16 and 17. The stack head is the top. The two widths are 384
and 768 data bits. Reading an operand consumes the slot and supplies
only the required prefix to the external operation.

| Module | Opcode suffixes after F930 | Result |
| --- | --- | --- |
| [SlicePredicates](check/vm/SlicePredicates.lean) | 15, 17, 18, 25, 27, 28 | A zero slice or an integer flag |
| [SliceCalls](check/vm/SliceCalls.lean) | 10, 11, 12, 16, 20, 21, 22, 26 | A slice or a propagated error |
| [SliceWords](check/vm/SliceWords.lean) | 13, 23 | A slice or a propagated error after reading an integer and a slice |

The 24-bit calls cost 34 to fetch. A binary call checks for two slots
before charging for its body. A unary call charges before fetching
the operand. Thus a missing operand and a short slice can have different
costs. The models track the first unpaid charge, the 50-unit exception
charge, the implicit return, and the commit flag.

The external functions provide zero slices, membership answers, return
slices and error codes. Reusing an output requires the input width and
reply assumptions stated by the corresponding theorem. For example,
SliceWords links successful calls separated by pushes of zero or one.
Each model has its own instruction grammar. The packet proofs use one
ordinary byte-aligned code cell of at most 127 bytes without references,
index or checksum. These models omit NaN, slice references and internal
library behavior.

## Counted slice calls

Three standalone Lean models cover seven intervals. All charge 34 for
the three-byte instruction. Each grammar also includes 70–72, DROP and
COMMIT. An exception adds 50 if the budget allows. The models track
the top-first stack, exit, gas, steps and a commit flag.

* SliceAggregate models F93001. The count must be positive and fit
  the remaining stack. The body costs 4350 times the count minus 2650.
* SliceChecks models F93000, F93002 and F93003. The single form checks
  depth before charging 61000. The variable forms inspect the header
  and count before charging. The shared form costs 58000 plus 3000 per
  item and the separate form costs 38500 plus 22500 per item.
* SlicePairs models F93014, F93024 and F93030. A count of zero fits.
  Each item needs two slots. The first two prices use integer division
  after multiplication. For counts below 2^30, 26 increments suffice
  to determine the divisor starting at four.

The v16 and v17 comparison assumes representable ordinary integers,
reference-free slices and no extra stack transfer charges. Local replay
uses one ordinary code cell with at most 127 bytes and no index or
checksum. Equivalence of caller-supplied results after argument order
conversion is a premise. The theorems leave external operations opaque
and project saved state to a flag. Native fixture checks are separate.

## Integer literals and quiet calls

[WordLiterals](check/vm/WordLiterals.lean) models F926 and F93031.
Each pushes a fixed integer with a charge of 26 or 34 respectively.
The grammar includes DROP, DUP, SWAP, integer equality and COMMIT.
A trace separates operand handling from payment of each charge.
A funded sequence of pushes prepends the constants in reverse order
and hands the remaining program the updated stack, charge and step count.

[WordCalls](check/vm/WordCalls.lean) models F920 through F925 and
B7F921 through B7F925. Quiet forms add eight units to the instruction
charge. Both forms check depth and types before charging the body.
A missing argument raises 2 and a wrong type raises 7. A refused call
raises 5 in ordinary mode and pushes zero in quiet mode. A quiet success
puts −1 above the ordinary result stack. F921 leaves no payload on success.
The chain theorem covers funded calls whose modeled steps return normally.

The interface supplies all call results. The optional unsigned input
check covers F920 through F923. Conversions for F924 and F925 remain
inside the interface. The v16 and v17 replay uses ordinary representable
integers, non-integer placeholders and no extra stack transfer charges.
Both grammars track commits with a flag. Packet proofs assume one
byte-aligned ordinary code cell of up to 127 bytes without references,
index or checksum. The two grammars are checked separately.

## Registered and optional calls

[RegisteredCalls](check/vm/RegisteredCalls.lean) checks three stack slots
before testing operand types, message validity, signature length and
key bounds. For F910 and F911, the first ten registrations share one
allowance and each further registration costs 4000. F914 and F915
each cost 3500 without consuming the allowance. These body charges
exclude instruction fetch. Both Boolean replies count after successful
preparation. The model pushes −1 for true and zero for false.

[OptionalCalls](check/vm/OptionalCalls.lean) tracks four integer operands
for F912 and two for F913. After preparation the respective costs are
1526 and 1276 including fetch, whether the opaque reply is absent or
contains three words. The v16 and v17 interface normalizes 27 and 28
in the third F912 stack slot to zero and one.

F912 has two observed validation orders. With two integers at the top,
a third integer outside 0 through 255, and a non-integer fourth value,
the C++ projection reports 5 and the Rust projection reports 7. Neither
invokes the external operation. The exactConflict theorem characterizes
when modeled receipts differ for a common initial state and external
function. The program must reach that mixed error with at least 76 gas
remaining, including 26 for fetch and 50 for the exception. The result
leaves the choice of protocol rule open.

Each grammar includes DROP and COMMIT. Successful sequence totals require
sufficient gas and normal termination. A receipt tracks exit, gas, steps,
a commit flag and the abstract stack. Native comparisons assume ordinary
representable integers and counters, data-only slices and no extra stack
transfer charges. Packet proofs cover one ordinary byte-aligned code cell
of up to 127 bytes without references, index or checksum. External results
are opaque. These models do not determine transaction persistence.

## Extension operands and charge events

[ExtensionCalls](check/vm/ExtensionCalls.lean) covers F93100 through
F93103 and F93200 through F93202 with DROP and COMMIT. The model checks
depth before an upfront charge, then checks fields from the top of the
stack. Suite selection checks that the tag fits a byte before inspecting
the four cells. The version limit applies after those fields pass.
The path form checks the remaining operands before the index limit.

The caller supplies the operation result, permitted lane values and an
ordered list of charge events. The meter carries the list of previously
loaded cell identifiers across calls. A first load costs 100 and a
repeat costs 25. The cutoff theorem gives the cumulative charge at
the first unpaid event. The link theorem describes the stack, steps,
state and continuation under successful checks and sufficient funds.

The model assumes ordinary representable integers and one byte-aligned
code cell of at most 127 bytes without references, index or checksum.
The local v16 and v17 replay uses fourteen public fixtures, suite success
at tag one and path depth one. It does not establish general event
generation, malformed input coverage or external library behavior.

## Unassigned instruction dispatch

[RejectedDispatch](check/vm/RejectedDispatch.lean) reuses Machine.decode
for an unassigned instruction or an instruction disabled by the version.
The attempted fetch costs 10. A funded fetch leads to an exception charge
of 50. If either stage exceeds the budget, exit −14 records the attempted
total. A fully paid rejection exits with 6 and a zero on the stack.

The byte reader takes a supplied classification of the next three bytes
in big-endian order. The unsupported instruction must be distinct from
NOP and COMMIT. With sufficient parser fuel, any finite prefix of these
two instructions is recovered and the suffix after rejection is ignored.
The firstUnpaid theorem covers a shortfall in the prefix. With a paid
prefix, fromBytes relates parsing to the exit, attempted charge, steps,
commit flag and stack. The model does not claim general rollback or
execution of arbitrary preceding instructions.

Local replay checked both endpoints of each of 122 unassigned intervals
for v16 and v17 with three prefixes and 21 budgets. The separate exhaustive
Rust dispatch comparison covered all 24-bit prefixes in both versions.
This enumeration checks classification only. The corresponding tables
share a source and are not independent protocol definitions.

## Paid bodies and direct exceptions

[PaidEffects](check/vm/PaidEffects.lean) separates the effect of a paid
instruction from failure in the next instruction or implicit return.
For a full 24-bit window, decode checks the selected interval and
Machine.decode charge at versions 4 and above. The table supplies the
assignment, introduction version and width. The shorter opcodes allow
every suffix in their intervals.

The ten modeled operations are 6D, 83FF, ED47, EDA7, EDB7, EDC7, EDFB,
F93015, F93025 and F93031. They use no data stack inputs. With valid
continuations and a readable c7 tuple, total and chain preserve c7 and
the incoming stack below the computed number of pushes. Payloads are
opaque and the saved slots represent only part of a continuation.

Three other operations can fail directly. RETALT checks the incoming
depth against a resolved arity. RETDATA first pushes the code slice.
For two present level-zero roots, COMMIT checks both depths. A positive
body exception costs another 50 after the cumulative fetch charge.
The statements exclude automatic commit, exception handlers and
rollback. They do not prove native equivalence for arbitrary programs.

## Programs of single-byte shuffles

[ShuffleProgram](check/vm/ShuffleProgram.lean) covers straight-line programs
of any finite length in CP0 ranges `00–0F` and `12–3F`. The decoder excludes
the longer forms starting at `10` and `11`. Stack positions count from the top.
The model uses the existing Machine definitions for instruction requirements,
depth changes and positions. The singleton theorem recovers the Machine receipt.

The minimum initial depth is computed backwards. A push supplies one slot to
the suffix. A pop consumes one. Concatenation checks the suffix requirement
at the depth produced by the prefix. Every output of a successful execution
comes from an in-bounds input position. Two output positions agree for every
assignment of natural values exactly when they refer to the same input slot.

Each instruction costs 18. A successful program also pays 5 for one implicit
return. After a paid valid prefix, a missing operand costs the next instruction
charge followed by 50 for exception handling. Falling short at either event
reports its attempted cumulative cost with internal code 14 (external −14).
Paying both reports underflow 2. The model separates failure payloads from
ordinary output and assumes a fresh execution with no earlier commit or
custom exception handler. It does not certify native decoding, object identity,
resource limits or the compiled implementations.

## Shuffle programs at bit boundaries

[ShuffleBits](check/vm/ShuffleBits.lean) parses CP0 instructions with an
initial byte in `00–3F`. It reads eight bits for short shuffles and sixteen
for `10` and `11`. The next byte of `10` holds two indices and must satisfy
`0 < i < j`. For `11` the whole next byte indexes the exchange with the top.
The singleton receipt agrees with Machine.compound and short-only execution
agrees with ShuffleProgram.run. Invalid pairs are executable faults.

The prefix theorem preserves arbitrary trailing bits. Whole encoded programs
decode in order with a fuel allowance derived from the bit count. A successful
paid program spends ten units per instruction plus its bit length and one
implicit return costing five. It reuses the earlier minimum depth and output
position map. For a nonempty tail below eight bits, zero padding selects the
fee if the padded key belongs to this family. A final long exchange with zero
to seven operand bits attempts the full 26 after a paid valid prefix. Its
exception costs another 50. Failure to pay either attempt yields internal
code 14 before invalid opcode 6 can be reported.

Inputs are the logical code bits of one cell with default exception handling.
An empty tail returns normally if paid. Unsupported instruction families
produce no model result. Native bit extraction, BOC framing and resource
limits remain separate from these theorems.

## First stopping instruction in a shuffle stream

[ShuffleStream](check/vm/ShuffleStream.lean) fetches only the next reached
instruction. Each successful fetch consumes bits. For any successful scan
and any initial counters, the streaming interpreter agrees with execution
of the decoded events. A failed instruction also determines the result
when the remaining bits cannot be decoded by this model. Replacing the
suffix after that instruction then leaves the result unchanged.

For any mixed word list followed by a truncated event, the priority theorem
splits the words at the first stop. It assumes neither a paid prefix nor
sufficient stack depth. Every preceding step is paid and has a valid
operation with enough operands. The prefix cost is ten per word plus its
bit length. An unpaid body stops at the attempted cumulative cost. After
a paid body, a malformed instruction or missing operand attempts another
50. If that payment fails, the exit is internal code 14 and the step count
is the prefix length plus three. Otherwise the exception is 6 or 2. An
unpaid body and a paid exception both take the prefix length plus two steps.

The model shares the prior single-cell and default exception assumptions.
A reached unsupported instruction yields no model result. No native
decoding, error handling or register semantics are certified here.

## Minimum gas for a decoded shuffle stream

[ShuffleBudget](check/vm/ShuffleBudget.lean) computes the report that
would be reached with enough gas. It adds the initial cost and each
reached instruction fee. The first malformed event or stack underflow
adds 50 and ends the run. Normal completion adds 5 for the implicit
return. Later events after a fault contribute nothing.

The resulting cumulative cost is the smallest budget that avoids
internal code 14. Paying it or more gives the same code, gas, step count
and stack, including when the code is 2 or 6. One unit below it gives
code 14 at that same attempted cost. A smaller budget can stop earlier,
with attempted cost above the budget and at most the threshold.

For example, starting at zero cost with two stack entries, the bytes
`01 11` pay 18 for the exchange, 26 for the incomplete wide instruction
and 50 for the exception. Budget 93 gives code 14 and budget 94 gives
code 6. An empty stack instead stops at the first instruction with a
threshold of 68.

The event theorems allow arbitrary initial counters. The connection to
the streaming reader assumes a successful decode of the whole bit list.
An unsupported suffix can violate that assumption even if execution
would stop earlier. The single-cell and default exception assumptions
above still apply.

### Budget changes with an unread suffix

[ShuffleReached](check/vm/ShuffleReached.lean) fetches instructions using
the current depth, stopping at the first malformed instruction or missing
operand. A trace exists exactly when some budget yields a report other
than exhaustion. Its attempted cost fixes the threshold at that depth.
The same report recurs at every budget at or above that cost. One unit
below, the attempted cost stays the same and the result is exhaustion.

For example, with four entries, the pop at index fifteen fails before
the trailing byte in `3f ff` is reached. Cost 68 suffices to report the
underflow. With sixteen entries the pop succeeds and the next byte is
outside this model. A small budget can exhaust before reaching such a
byte, so a single exhaustion report does not establish trace coverage.

### Metering decoded shuffle plans

[ShuffleBatch](check/vm/ShuffleBatch.lean) takes a list of already decoded
instructions. Each supplies a fee and a valid plan of stack moves. The
flattened moves determine the required depth and output slots. Fees and
step counts retain instruction boundaries. A single instruction agrees
with Compound.metered on its exit code, attempted gas and successful stack.

A successful prefix with its instruction fees paid passes the updated
stack, cumulative charge and step count to the suffix. Finishing the whole
plan also requires five units for implicit return. At the first instruction
lacking an operand after such a prefix, the model attempts the instruction
fee before the extra 50 units for the exception. It distinguishes running
out of gas at either charge from a paid underflow. None of those three
branches executes the remaining instructions.

The examples use a helper that selects a single-byte move or a compound
plan. The proofs assume the plans and fees as inputs. They do not establish
bitstream decoding, fee selection for encoded inputs, invalid plan behavior
or native resource bounds.

### Reading mixed shuffle instructions

[ShuffleDecode](check/vm/ShuffleDecode.lean) reads a complete byte list.
It recognizes heads 00–5f, 66 and 6c (hex), checks operand widths and
byte bounds, then requires a valid ShuffleBatch step. The 10 and 11 heads
each take one extra byte. The 54 head takes two in big-endian order.
The other 40–57 heads, 5e, 5f and 6c each take one. The remaining heads
take none. The byte partition is accepted exactly when every step exists.

For this profile, normal completion requires and suffices to have the
depth required by the flattened moves and gas at least ten per instruction
plus eight per byte plus five for the return. On ShuffleBits words whose
events all supply actions, the packed bits match and both executions
agree at any budget, including failures. This comparison materializes
the slot map in top-first order.

An unsupported head, short operand or invalid plan causes the decoder
to reject the whole list even after a valid prefix. This is a domain
check. It does not predict the cost of a malformed fetch, whether execution
reaches it, the meaning of other VM instructions or partial-byte tails.

### Pricing an invalid shuffle fetch

[ShuffleFault](check/vm/ShuffleFault.lean) takes a supplied list of valid
steps and invalid tokens with supplied prices. A valid prefix followed by
an invalid token exits with code 6 exactly when the stack can execute the
prefix and gas covers the prior bill, prefix, invalid dispatch and 50 for
the exception. With one unit less and a successful prefix execution,
the result is code 14. An earlier stack shortage or exhausted budget
can prevent the invalid fetch. A clean list agrees with ShuffleBatch.

For the selected classes, invalidFee reads bits most significant first.
It passes the first byte, the next four bits as a nibble and the original
bit count to partialFee. Missing lookahead bits are padded on the right
with zeros. Only fields obtained this way describe a real suffix.
An empty suffix has no price. The unassigned hexadecimal prefixes 548–54f
and 6c0 cost 10. A short registered instruction in this profile costs
10 plus its full width of 8, 16 or 24 bits. An absent price
leaves instruction validity undecided.

The token results do not derive the split into prefix and suffix from
arbitrary raw bits or cover all invalid operands.

### Reading raw shuffle bits

[ShuffleRaw](check/vm/ShuffleRaw.lean) reads the bit list directly.
The scanner preserves every valid encoded prefix, including its order,
for any following bits. On a complete encoded list the evaluator agrees
with the byte evaluator for any budget and initial stack of natural numbers.

If invalidFee prices the suffix, the scanner cannot fetch a valid step
there. This includes the two reserved ranges even with a full operand.
After an encoded prefix, exit 6 occurs exactly when the stack can execute
the prefix and the budget covers ten per prefix instruction, eight per
prefix byte, the suffix price and the 50-unit exception charge. If the
prefix ran successfully and was paid, charged gives the resulting report
even when the remaining budget cannot cover the fault.

The scanner can return no result when it lacks a step and a price.
For example, a complete 10 11 (hex) has an invalid operand outside these
priced suffixes. The scan does not model arbitrary unsupported tails.

### Reading a complete exchange operand

[ShuffleWhole](check/vm/ShuffleWhole.lean) extends the raw scanner for
hexadecimal 10 followed by a full operand byte. The high nibble must be
positive and strictly smaller than the low nibble. Valid operands keep
scanning the remaining bits. A terminal valid exchange after an encoded
prefix agrees with running the corresponding batch.

An invalid pair ends scanning with a 26-unit fault token regardless of
the remaining bits. With an encoded prefix the result is code 6 exactly
when the stack can execute that prefix and gas covers ten per prefix
instruction, eight per prefix byte and 76 for dispatch and exception.
At the invalid instruction the pair check precedes stack access.
Earlier failures can still preempt this result.

Every report already returned by ShuffleRaw is preserved. This extension
handles the complete 10 11 case left unpriced there. Other unsupported
input can still yield no report, including a valid exchange followed by
an unsupported tail.

### Stopping before an unsupported suffix

[ShuffleFirst](check/vm/ShuffleFirst.lean) fetches one supported step,
charges it and runs its stack moves before fetching the next step.
When no step is available it uses the complete exchange scanner. It
preserves every successful scan. A paid and executable prefix resumes
with its updated stack, charge and step count. Insufficient gas or stack
can produce a report before a later unsupported byte would be reached.

[ShuffleReach](check/vm/ShuffleReach.lean) computes the maximal initial
sequence of supported steps. Starting with a charge within budget, the
stepwise evaluator returns no report exactly when the scanner returns
none, the initial stack meets the depth requirement for that sequence
and the remaining gas covers its instruction fees. No implicit return
fee is included in this threshold. Equal stack depths suffice to preserve
this absence of a report across different values. The model leaves
execution of the unsupported suffix unspecified.

## Selecting code pages

[PageChain](check/vm/PageChain.lean) reads finite sequences of complete
FFxx selections in a single cell. The Lean audit builds the PageRows
support object from all 756 interval starts in [ranges.tsv](check/vm/ranges.tsv)
using [page_rows.py](check/page_rows.py). Lean checks the FF and DB
candidate lists and uses Machine.decode to price the supported words.

In the default page-zero environment FF00 preserves the stack. FFF0
consumes a zero integer on success. Other immediate pages and nonzero
in-range stack pages fail with code 6. A missing, noninteger or out-of-range
operand gives code 2, 7 or 5 respectively. The model uses integers and
nulls with the top first.

Each successful selection costs 26. Falling off the end adds 5.
Explicit RET and RETALT add 26 and return 0 and 1 respectively.
A failing selection costs 26 followed by 50 for the exception.
Insufficient budget reports the first unpaid cumulative charge.
Changing the suffix after the first refusal cannot change the outcome.
The model assumes default continuations. It excludes reached partial
instructions, implicit jumps across cells and other reached opcodes.

## Implicit jumps and cell loads

[PageFetch](check/vm/PageFetch.lean) extends the single-cell page model
to ordinary chains with one reference per link. It checks the FF00 and
successful FFF0 prefix cells and carries the remaining stack into the
next cell. With no bits left, an implicit jump costs 10 before a first
load costing 100. An empty final cell adds 5 for the implicit return.
If a cell ends in FF followed by zero to seven bits, the VM attempts a
26-unit fetch and a 50-unit exception with code 6. A child cannot supply
the missing bits. The first unpaid charge determines the exhaustion cost.

[PageReload](check/vm/PageReload.lean) models a separate root program.
Each PUSHREF, PUSHREFSLICE or PUSHREFCONT consumes one reference and is
followed by DROP. Both instructions cost 18 each. The slice and
continuation forms also load the cell. PUSHREF alone leaves it unread.
One last reference supplies the implicit jump target. A load costs 25
if the key was already present and 100 otherwise. The same prefix saves
75 on entry to a previously loaded target. For example, PUSHREFSLICE and
DROP followed by a jump to the same empty cell and an implicit return
cost 176. Loading a different cell before jumping to the empty cell
costs 251. The continuation after this jump uses the single-cell model.

These results assume ordinary cells, default continuations and page zero,
and enough stack capacity for the temporary push. The chain assumes cold
loads. The separate root model takes initial cache membership and reference
keys as inputs. Its list semantics allow arbitrary lengths. A physical
root with the final jump reference has room for at most three push pairs.
The models do not decode a bag of cells, derive reference identities,
or track a cache across transactions.

### Standard address store capacity

[AddressStore.lean](check/vm/AddressStore.lean) compares the exact
layout check in Machine.Address with a prefix parser followed by an
append of the whole slice. The comparison covers FA52 through FA55
on non-null slices with a readable 267-bit standard address prefix
without anycast, a valid destination, and enough gas. It assumes that
prefix parsing succeeds and that the references can be read.

The two results differ exactly when the source carries trailing bits
or references and the entire append fits within 1,023 bits and four
references. The model preserves reference order. Quiet success returns
the extended builder and false. Quiet failure restores the source and
builder with an implicit true flag. Strict failure signals overflow.

This comparison describes the two choices. It does not establish which
one the protocol requires or prove either native implementation correct.

### Exhaustion during a standard address store

[AddressBudget.lean](check/vm/AddressBudget.lean) adds the execution
budget for NEWC, STSLICE, a standard address store and implicit return.
It uses the same input restrictions except that gas may run out.
The first two operations must have valid operands and the initial
slice must fit in the empty builder. The model assumes no gas credit.

For differing store decisions the strict reports first differ at 62
gas. At that point overflow attempts 112 gas and success attempts 67.
Both can still report exhaustion. Quiet reports first differ at 67
when the result is visible. Capping the attempted gas at the supplied
budget distinguishes only strict outcomes with a budget above 67.
This cap models a quantity of gas, not a full transaction fee.

### Conditional persistent marker after address storage

[AddressMarker.lean](check/vm/AddressMarker.lean) uses the same input
domain as AddressBudget. After the store, the quiet variant uses IFRET
to return immediately on failure. Otherwise PUSHREF and POP c4 install
a constant marker distinct from the initial value. There is no earlier
commit. The model reports the final committed value or its absence,
not the tentative register contents during execution.

For differing store decisions, committed outcomes first differ at 80
gas for quiet stores and 111 for strict stores. The capped amounts only
differ above those thresholds. The quiet success path requires 129 gas
to commit the new marker. These claims use a fixed instruction schedule
and exclude transaction-level storage fees and actions.

### Address program compute receipts

[AddressReceipt.lean](check/vm/AddressReceipt.lean) projects the direct
return and conditional marker programs onto charged gas, compute exit
and a data change flag. The prefix is already paid. The remaining gas
budget caps the amount charged for the address sequence. The comparison
of compute fees assumes a shared positive linear price per gas unit.

In the marker program, a quiet failure that returns successfully leaves
the original data in place. Exhaustion and unhandled overflow also leave
it in place through rollback. A successful marker write changes the
account data only if the marker and original value are distinct. The
model assumes this distinction and no later action rollback. It does
not compute storage fees, other balance changes or transaction roots.

### Empty-body follow-up after a conditional address store

[AddressFollow.lean](check/vm/AddressFollow.lean) projects accounts
onto data identity and signed balance. A subsequent successful empty
message returns early without modifying C4. It has a common net credit
and a separately supplied compute fee. This projection preserves both
data equality and the balance gap. It excludes transaction history,
which can differ even for equal projected accounts.

Under AddressReceipt's assumptions, with distinct data and marker,
positive store gas price and differing store decisions, the projections
first differ at 81 gas for quiet stores and 111 for strict stores.
The former can differ in balance alone before the marker is committed.
The latter can differ in data alone at exactly 111.

### Exhaustion arguments and equal account projections

[AddressHistory.lean](check/vm/AddressHistory.lean) models the optional
exhaustion argument as the prefix plus the attempted gas. For opposite
store decisions under the AddressFollow assumptions, the projected data
and balance agree while the arguments differ exactly at budgets 62
through 110 for strict stores and 80 for quiet stores. At the quiet
boundary, one path returns early while the other exhausts its budget.

This theorem concerns the argument and projected account. It does not
assert that serialized transactions differ only in this field. Step
counts and exit codes can also differ. A subsequent transaction can
carry the previous transaction hash even when account data agree.

### Integer store rejection priority

[IntegerPriority.lean](check/vm/IntegerPriority.lean) compares the
capacity-first Machine.IntegerStore write with validation of the value
first. It assumes a decoded store, valid width and well-typed operands.
The two policies disagree for a strict NaN or when space is insufficient
and the value is NaN or outside the representable range. Quiet rejection
retains the operands in their original order. For NaN with space available
both quiet paths return the same flag.

Both policies agree on whether the VM raises an exception. With the same
setup and instruction costs, the disagreement is observable only when
gas covers the implicit return or exception charge. This comparison
does not choose the protocol rule or establish native equivalence.

### Integer store dispatch and gas

[IntegerDispatch.lean](check/vm/IntegerDispatch.lean) connects the
priority comparison to the IntegerStore instruction model. Both paths
share the existing checks for truncated code, stack depth, width and
operand types. Only the write step changes. The exactGap theorem
characterizes when the two modeled reports differ, including setup
costs, the opcode charge and the final return or exception charge.
The shared checks are an assumption about the alternative path.
The result does not establish equivalence to native decoding.

### Dynamic integer store operands

[IntegerEntry.lean](check/vm/IntegerEntry.lean) models CF00 through CF07
with the stack top first. It requires three items before inspecting
the width. A non-integer width reports a type error. A NaN width or
a width outside the signed or unsigned limit reports a range error
before validation of the other operands. Reversal swaps the positions
of the builder and value. The modeled result describes the instruction
outputs only, excluding the untouched tail.

Both write policies have the same success status even when they disagree
on the error code or quiet flag. The input is already decoded and the
model assumes enough gas. It does not prove native decoder equivalence.

### Mapping ordered operands to the integer store model

[IntegerStack.lean](check/vm/IntegerStack.lean) proves that the ordered
entry model and the tag-based instruction model agree on CF00 through
CF07 for either rejection policy. The mapping distinguishes short
stacks, invalid widths and operand faults. It preserves reversal,
signed limits and NaN values. The proof covers arbitrary stack tails
but compares only the instruction outputs.

The metered comparison takes a supplied cost list through the opcode.
The tag summary does not encode how the input stack was built. Native
decoding and the cost of preparing operands require separate checks.

For CF00–CF07, IntegerStack.restoredReport covers both validation orders
with supplied costs. A metered zero exit with a nonzero leading receipt
flag implies quiet mode and a flag of -1 or 1. Decoding the two operand
indices restores the original top-first operands under that flag followed
by the untouched tail. The width is consumed. This decoder is only for
quiet rejection receipts. It does not reconstruct successful writes or
the contents of a builder from its length.

For successful CF00–CF07 writes, IntegerStack.receipt proves the receipt
length and recovers the input integer from the payload under either
validation order. The accumulator reads most significant bit first and
uses the sign bit for signed values, including the empty encoding of
zero. This result assumes a fitting value and available capacity. It
does not prove the native builder implementation or its cell digest.

IntegerStack.storeLoad connects CF00–07 store receipts to D700–07 load
dispatch with the same signedness. For valid widths, fitting values and
sufficient capacity it proves the encoded value, remaining slice window
or preload result, and quiet load flag. The load starts at the stored
payload with any suffix and reference count. Positioning the slice,
building and opening a cell, and gas costs are outside this theorem.

IntegerStack.meteredLoad and exhaustedLoad apply a fixed charge schedule
to the successful write/read model. Start with an empty builder and
a fitting integer, drop the quiet write flag if present, optionally
append one valid slice, then finalize, open on first access and load
using PUSHINT16 for the width. The modeled minimum is 781 plus 18 each
for reversed order, quiet write and optional append. ENDC allocation
and CTOS first access are separate charges. At the first unpaid charge,
the model returns code 14 (native -14) and just the cumulative gas.
The schedule assumes valid intermediate operations. Slice placement,
native cell creation and cache state remain external assumptions.

IntegerStack.executeSequence derives the append charge, suffix and
reference count from a single optional slice. With a valid store and
matching load, completed characterizes success by capacity and budget.
Appending an empty slice still costs 18. On overflow STSLICE stops the
sequence before ENDC. The exception costs 50, with code 8 if covered
and out-of-gas if the exception itself is unpaid. The model uses lengths
and reference counts and assumes the source slice exists.

IntegerReopen uses RefFlow.schedule for repeated CTOS on the same
ordinary cell. Each extra DUP, CTOS and DROP adds 79, including a
25-unit repeat access. An initially cached key saves 75. Zero extra
passes with a cold key agree with IntegerStack.executeSequence, and
failed append admission bypasses all opens. The model assumes a stable
cell key, a valid write and sufficient stack space. It does not derive
cell identity from the native representation.

IntegerReopen.program emits the byte-aligned, single-cell fixture.
decodeCell checks the prescribed prefix and parses the repeated opens,
the final CTOS, a nonnegative PUSHINT16 width and the D7 load. With
a valid store, matching load, sufficient builder space and a stable key,
executable combines the code-size check and the modeled budget test.
The fixed part takes 12 to 15 bytes. Each extra pass takes three, so
at most 37 or 38 fit. This parser covers this fixture only and does
not verify the VM decoder or programs that continue in another cell.

IntegerReopen.splitPaid covers a single implicit continuation reference
between complete passes. The first cell ends after ENDC or a DROP,
and the second ends with the load. Concatenating their bytes recovers
the original program. The first cell fits 39 or 40 passes and the
second fits 40. With distinct data and code keys, the added cost is
10 plus the continuation access tariff (100 cold or 25 cached).
The reference link and key identities are inputs to the model.

IntegerReopen.routeTotal extends the charge calculation to a finite
chain. Each pair in the route specifies the number of complete passes
before a jump and the key of the next code cell. Distinct continuation
keys absent from the initial cache and different from the data key
add 110 per jump. Data access history persists across the entire chain.
Each middle cell fits at most 42 passes. Concatenating the code bytes
recovers the unsplit fixture. The route, key identities and reference
links are supplied, and the model does not establish native graph limits.

IntegerReopen.allKeys permits shared or previously seen continuation
keys in a finite route with a duplicate-free initial cache. To compute
the total it counts the data key first, then prices the target list
against that updated cache. Intermediate gas checks still follow the
actual order of accesses. For a single jump, sharing the data key
saves 75 relative to a distinct cold target. Key equality is supplied
to the model. The theorem does not require every modeled route to
have a physical cell representation.

IntegerReopen.firstAccess compares an initially absent key with the
same key preloaded. The ordered RefFlow schedules differ only at the
first load of that key. If the preceding operations cost P, the warm
prefix through the load succeeds while the cold prefix fails exactly
for budgets from P+25 through P+99. For budgets from P through P+24,
both fail and report different cumulative gas. These prefix results
use the supplied operation trace and do not predict later success.

For each RefFlow trace prefix, IntegerReopen.prefixBudget characterizes
successful replay with a duplicate-free extended cache. Each added key
that occurs in the prefix reduces the required budget by 75 exactly once.
Unused keys contribute zero. This concerns scheduled cost and success,
without comparing actual expenditure after early failure.

IntegerReopen.overlapBudget extends this prefix criterion to arbitrary
lists of keys. Duplicate preloads, keys already cached and keys unused
in the prefix do not contribute any further savings. Cache membership
determines charges even if the initial list itself contains duplicates.

IntegerReopen.setupFailure and setupPaid split RefFlow execution at an
arbitrary setup boundary. An unfunded setup returns its first overspend
unchanged. After a funded setup, replay the body with the remaining
budget, setup keys and emitted stack entries. Add setup expenditure to
the resulting charge and to the singleton failure stack on exhaustion.

IntegerPriority.strictNanVisible proves that after operand and width validation, strict NaN store reports differ exactly when the budget covers the prefix and the 50 gas exception charge. With the prefix paid, strictNanReceipts gives both reports. Below that threshold both report out of gas. At or above it the capacity-first model reports 8 for overflow or 5 otherwise, and the value-first model reports 4. This projection excludes custom handlers.

IntegerPriority.nanCommitGap compares quiet NaN writes followed by
EQINT against either sign, IFRET and PUSHINT 0. With validated operands
and identical prefix costs through the store, only a capacity conflict
can separate the two success decisions. Exactly one path finishes at
budgets from prefix cost plus 44 through prefix cost plus 66. The
fully funded difference of 23 gas changes direction with the comparison.
This is a VM projection without transaction pricing.

SpecialMeter compares immediate and delayed exhaustion checks on CF23
early rejection after three setup instructions. The attempted charges
differ exactly at budgets 80 through 579. Capping at the transaction
limit gives the same billed gas after a funded prefix. The fee theorem
uses a common linear price and excludes flat fees. Equal fees do not
imply identical receipts or transaction roots.

QuietProjection models an isolated cold XLOADQ refusal on a cell with
an optional DROP of the flag. The current OpenCell projection keeps
only zero, while the stack effect in doc/tvm.tex (D73B) retains the
input cell below zero. The difference is visible from 131 gas for
XLOADQ alone and 149 with DROP. Both variants charge the same gas
on these traces. The model assumes failure of the underlying load.
It does not decide which exotic cells load or change version policy.

For cachedRefusal the failure is still assumed. A prior registration in
the supplied initial cache or load history reduces the modeled load
charge from 100 to 25. The stack difference then becomes visible at
56 gas, or 74 with DROP. Gas excludes the cost of the prior history.
This does not determine which loads production code registers.

For repeated failed XLOADQ with registration, a single DROP between
loads reuses the top cell under the retaining policy. Clearing both
outputs instead exposes the next input. With equal attempted keys the
extra DROP costs 18 per transition on fully funded runs. reloadGas
models the first unpaid charge and includes one final return. It assumes
no other charges or cache resets.

failedSteps consumes top-first inputs and returns bottom-first outputs.
failedStack derives both the attempted keys and the final stack above
an arbitrary base. reloadCharge connects that execution to reloadGas.
On exhaustion reloadResult reports internal code 14 and only the
first unpaid cumulative charge. External receipts use -14.

reloadSuccess and reloadExhausted specify the full budget threshold
and the first unpaid charge. With an empty initial cache and one DROP
between failures, singleDropGap gives a difference of 75 gas for each
distinct key beyond the first. singleDropWindow characterizes exactly
when only the retaining policy finishes within the budget.

AddressStore.strictEnd relates the strict store predicate to reading a
complete MsgMetadata field sequence with no residual bits or references.
It assumes a valid four-bit constructor, uint32 depth and a standard
267-bit address without anycast. A duplicate uint64 timestamp can mask
a trailing payload if only the value is checked. For a whole-slice store
with at most four references, up to 656 trailing bits fit with the time.
At 657 through 720 bits the address fits but appending the time fails.
These bounds concern cell capacity, independent of the gas budget.

AddressStore.metaIff proves both directions of the MsgMetadata prefix
codec in the shared standard-address domain. It checks the zero tag
and 100 address prefix and preserves the depth, workchain, account and
time as wire bits. Success reconstructs the exact input with its
unconsumed bits and references. metaRemainder connects this result to
readTime. This model does not require exhaustion of an enclosing slice,
interpret numeric fields, or specify cursor state after an error.

AddressStore.tailCodec starts after routing addresses and forwarding
fees. It consumes one message reference followed by the two optional
fields of a v2 envelope. Structural prefix decoding preserves unused
bits and references. readEnvelopeEnd models complete consumption on
the common standard-address subset. It requires tag 4 when both fields
are absent and tag 5 otherwise. The caller supplies the decoded tag
choice. The routing prefix and the referenced message remain opaque.

AddressStore.regularRound adds the tag, two regular intermediate
addresses and the forwarding fee to the envelope ending. Each address
uses an eight-bit field with value 0 through 96. The fee uses a four-bit
byte count and the shortest unsigned big-endian representation, with
zero encoded by an empty amount. The round trip covers both tags and
the standard metadata subset. Simple and extended routing addresses
and the contents of the referenced message are outside this theorem.

AddressStore.allRoutes covers regular, simple and extended intermediate
addresses in either position. The signed workchain is preserved as its
8- or 32-bit wire word. hopUnique rules out ambiguous prefix decoding.
With canonical fees and standard metadata, envelopeLimit bounds the
root at 757 bits and exactly one message reference. This is the generic
wire format. The C++ Record_std entry point requires two regular hops.
The theorem treats the referenced message as opaque.

AddressStore.linkedRound resolves the envelope message reference in a
supplied cell table. It covers internal messages with standard endpoints
without anycast, canonical amounts, no extra currencies and no StateInit.
It preserves the three flags, timestamps as wire bits, and the inline
body or its child reference. inlineFits characterizes root capacity.
childFits bounds the message root only. The model assumes the table
contains the specified message and does not authenticate cell identities,
decode child body contents or validate transactions.

AddressStore.linkedBounce follows a bounced internal message through
inline or referenced NewBounceBody data to the original body and
NewBounceOriginalInfo. The signed exit code uses a 32-bit wire word.
The body has exactly two ordered references and 73 or 137 bits according
to compute phase presence. Original information assumes an empty extra
currency dictionary. The theorem takes the table links as hypotheses.
It does not derive the bounce decision, authenticate identities, or
interpret the original application payload.

### Return decisions for linked internal messages

`vm/BounceDecision` reads the decoded bounce flag and value and relates them
to `block/ReturnPhase`. The caller supplies the execution outcome, capped
fine inputs and fee quote. Successful actions are assumed to carry neither
a state-limit failure nor a bounce request. For an eligible failure,
exactly covering gas, fine and forwarding fees sends a zero-value reply.
Conservation uses the existing no-rent, non-burning model. This does not
derive execution flags, validate the cell table or authenticate addresses.

The priced variant computes the quote from a tariff and supplied storage
counts. It rounds the combined bit and cell costs up once, then rounds
the local fraction down. When the mathematical quote fits 64 bits, the
128-bit accumulator and low-word model agree with it and the remaining
fee fits the 120-bit field. This assumes already loaded unsigned inputs.
The proof does not traverse the cell graph or choose the tariff.

For a supplied table of cell identities, widths and references, the
storage walk starts at the original body and information references
without charging the enclosing root. On success the visited list has no
duplicates and covers exactly the reachable keys. Missing entries and
exhausted traversal fuel return no quote. Identity assignment, validity
of the cell graph and production resource limits are external assumptions.

A finite domain containing both roots and every child, with a table
entry of at most four references for each domain key, suffices for
completion in two plus four times the domain length traversal steps.
Extra steps preserve the visited order. The linked decision theorem
takes the two storage roots separately from the envelope lookup.
This bound counts worklist steps, not lookup time, gas or VM limits.

For an emitted new-format bounce, `priceEnvelope` checks the bounced
flag, resolves the body and uses its two references for storage pricing.
The same payload lookup decodes the original information and supplies
widths and child references. Missing original or information cells fail.
This reconstructs the quote for an existing reply. It does not establish
that the supplied identities are authentic or that a reply was required.

`checkReply` decodes an internal message and checks its bounce flags,
returned amount and remaining forwarding fee against the decoded
original amount, reconstructed quote and supplied execution outcome.
Passing implies conservation and, for a bounce-enabled input of the
same amount, a send decision. This does not authenticate the sender,
match transaction identities or derive the execution outcome.

`checkPair` checks both wire messages for a full-body new-format reply
with standard addresses unchanged by rewriting. It compares the resolved
original payload, reversed endpoints, original amount and timestamps,
low flag bits, failure phase, reply clock and accounting. Transaction
start, previous output count, current time and execution outcome are
supplied. It does not validate the exit code, compute metadata or cell
identities, or establish that the pair belongs to a particular block.

`checkTrace` adds a comparison with supplied transaction failure fields.
Skipped execution carries a negated reason without counters. Compute
and action failures carry the corresponding exit or result code plus
gas used and VM steps. The gas counter is separate from the gas charge.
The checker does not execute the transaction or decode its descriptor.

### Ordinary bounce descriptions

`vm/BounceDescription` parses a restricted ordinary aborted transaction
description and its ordered leaf bitstrings. It reads the credit, gas
charge, failure fields, action fee, storage counts and forwarding split.
The verifier compares these with the message pair and graph traversal.
The supported layout has storage before credit, collected rent without due fees,
unchanged status, no extra currencies, a successful bounce and no
destruction. For failed actions the recorded action fee represents the
already capped fine. State-limit and request flags are supplied.
Unobserved fields such as VM state hashes are skipped by width.
The proofs cover successful verification and selected parsing rules,
not arbitrary transactions or authentication of the supplied cells.

The description parser has round-trip and truncation results for
canonical variable-width words, including compatibility with the
internal message amount encoder. A successful parse consumes the length
prefix and eight bits per declared byte, leaving the suffix untouched.

For a single output at dictionary key zero, `transaction` reads the
transaction clock, account bits, total fees, both message links and
the description from a supplied cell table. Accepted replies conserve
incoming value plus collected rent across returned value, remaining fee and total fees.
The checker does not follow the state update, validate previous history,
authenticate cell identities or infer the failed action trigger flags.

`checkUpdate` additionally follows the second transaction reference and
requires a leaf containing tag 0x72 and the two expected 256-bit account
identifiers in order. An accepted transaction has a unique such pair.
The account reader supplies the expected identifiers. This does not
derive the state transition or compute account hashes in Lean.

`checkedStep` additionally reads the pre- and post-transaction
ShardAccount wrappers. It binds their account references to the update,
compares the previous transaction record and requires a strictly later
logical time. The post record contains the supplied transaction key and
the decoded transaction time. A chain of successful history steps for
a fixed table, starting wrapper and key sequence has a unique final
wrapper and advances logical time when nonempty. History steps alone
do not check message accounting, cell identities or account execution.

`withBalance` checks that collected storage fees came from the previous
account balance. For accepted inputs the old balance plus incoming value
equals the new balance plus returned value, remaining forwarding fee and
total transaction fees. Account balances are supplied by a reader. This
does not compute the rent schedule or cover arrears or status changes.

### Account-backed bounce balances

`vm/BounceAccount` reads the Account reference of each ShardAccount
and derives the two native balances used in the conservation equation.
It handles an absent account or a standard active account without due
payment or extra currencies. It checks transaction status bits, active
addresses and the post-payment time and logical time for a single output.
The base reader checks StateInit shape and reference count. On its own it does not
authenticate keys, execute code, recompute storage statistics or validate
the supplied rent schedule.

`priced` uses the recorded cell and bit counts and last payment time
to compute storage rent from a supplied chronological schedule. It
clips each interval to the billing window, selects ordinary or masterchain
rates and rounds up once after summing the scaled charges. The pre-balance
equals the post-balance plus this computed charge on acceptance.
Special status and chain selection are external. The calculation assumes
nonnegative arithmetic without machine overflow and no prior arrears.
For active post-state accounts, the last payment field must be zero
for special accounts and equal the transaction time otherwise. The
same special flag drives both this check and the rent exemption.

For ordinary active accounts without extra currencies, `metered` recounts both storage slices from last_trans_lt through StateInit and their distinct reachable children before accepting the fee check. Absent accounts carry no statistics. Keys and payloads are supplied, and this does not validate hashes, incremental cache updates or special cell semantics.

Given correct old counts and unchanged ordered references over one shared table, `adjustExact` proves that replacing the root width gives the same result as recounting. `adjustedUsage` relates this to the decoded active post-state. A changed reference requires a separate recount. This does not show which path the runtime selected or establish cache validity.

For active v16/17 accounts with a valid configuration and no extra currencies, `details` retains dictionary hash presence. `needsFull` selects recount on ordered reference changes or when dictionary storage is enabled off the masterchain and the old hash is missing above 25 cells. `updateExact` proves equality to recount given a successful old count in the shared table. This excludes dictionary hash computation, missing old slices and later protocol exceptions.

For active account pairs `checkOutput` checks stored cells and bits plus StorageExtraInfo. Given an accurate old count, `outputExact` relates acceptance to an independent new count and the dictionary policy. An incremental update with storage enabled off the masterchain must preserve the decoded hash value. A full count checks presence at the supplied inclusive threshold only. The model assumes successful dictionary construction and does not derive the new hash.

`checkOrdinary` additionally checks enabled off-masterchain rebuilds against the ordinary graph. At or above the configured threshold, `ordinaryOutput` requires a nonempty checked trie whose root matches the decoded field under a supplied 256-bit digest function. Below threshold it still requires successful graph traversal and construction. The graph identities and digest implementation remain external.

Given accurate old counts and active layouts, `ordinaryReuse` characterizes acceptance by recount and unchanged storage field. On a full rebuild below threshold, `ordinaryBelow` requires recount, no field and successful ordinary row extraction. At or above threshold, `ordinaryGraph` ties the checked root to a trie whose lookups recover reachability, incoming multiplicity and zero Merkle depth for every 256-bit key. These statements assume enabled storage outside the masterchain.

`meteredStorage` combines pricing and both usage checks with storage validation of the same shard accounts. The storage check accepts two exact account_none cells or a pair passing `checkOrdinary`. It excludes creation and removal. Absent cells carry no storage statistics. The storage check alone does not validate transaction flags or fees.

`rentChain` threads successive shard wrappers through metered storage checks under one fixed read table and configuration. Successful replay sums collected storage fees exactly to the initial balance minus the final balance. Nonempty chains advance logical time. The same starting wrapper and transaction IDs determine the final decoded shard and rent total. The empty chain requires an unchanged wrapper and readable account.

`bounceTotals` reads incoming value, returned value, remaining forwarding fees and transaction fees by transaction ID. Its totals add across concatenated segments. For every successful rent chain, initial balance plus incoming value equals final balance plus the other three totals. Equivalently incoming value plus collected rent covers the other three totals exactly. This accounts for recorded output messages without assuming downstream delivery.

`pendingBounces` projects index-zero output references in transaction order. Each row binds the transaction and both message keys to the message container and the outgoing value, residual fee and creation time to the decoded output. On accepted chains the sums preserve the recorded amounts. Repeated IDs are retained. The projection alone does not certify acceptance, enqueueing or delivery.

`queueBatch` checks equal-length ordered lists of pending outputs and EnqueuedMsg cell references. It follows each envelope and checks the message reference, remaining fee and creation time for newly queued messages. Only v1 envelopes with regular addresses and a caller-supplied route are covered. Cell identities, routing, actual queue membership and delivery are external.

`queueMember` checks a 352-bit key and inline value against a supplied nonempty OutMsgQueue wrapper. Successful lookup is equivalent to a path with matching labels, branch directions and 64-bit augmentation widths. The value is unique. Unvisited siblings, augmentation minima, route selection and the authenticity of the supplied cell table remain external.

`queueMinimum` traverses both children at each fork of a nonempty outbound queue. It checks each leaf against the creation time of its referenced internal message under a v1 regular envelope, each fork against the child minimum and the wrapper against the root. On success the reported time occurs among the collected times and bounds all of them from below. This assumes a supplied cell table and excludes emitted-time overrides.

For a successful nonempty scan, `earliestMember` exhibits a 352-bit path attaining the minimum and `memberBound` bounds every member by its referenced message creation time. The inline enqueue timestamp can differ. `queueSummary` also recognizes the empty wrapper with a zero augmentation and no references.

`queueDelete` compares the complete ordered key and inline value lists of two supplied snapshots. Enumeration and path membership agree in both directions. Acceptance removes the specified key and preserves every other key and inline value, including when the target is absent. Augmentation values and the authenticity of referenced cells require separate checks.

`queueWrite` checks insertion and replacement. The new snapshot must contain exactly one target row with the supplied inline value. All other rows must remain unchanged in order. This checks the supplied snapshots without proving a runtime write succeeded.

`queueAdd` checks the Add-only policy of the C++ outbound queue. It excludes both overwrites and repeated identical writes. `queueTake` requires the supplied previous value and checks removal of its key. Both check successful snapshot transitions only. Runtime error handling and other implementations require separate evidence.

`addCount` proves each accepted Add increases the enumerated leaf count by exactly one and the reverse snapshots satisfy `queueTake` with that same binding. The result concerns the logical queue. It does not establish consistency of external counters on failed operations.

`takeCount` proves each successful removal reduces the enumerated leaf count by exactly one. `rowsDistinct` derives key uniqueness from branch bits even for shared children. Neither result assumes that the external counter matches the leaf count.

`queueTrace` threads each supplied output into the next strict Add or Take. For every accepted trace, initial leaves plus additions equal final leaves plus removals. The empty trace also requires a readable snapshot. The checker does not infer operation order from block endpoints or verify external counters.

`traceMember` equates endpoint membership for every key and inline value with a fold over just the initial membership and operation fields. A matching Take clears the binding and a matching Add selects exactly the new value. Steps on other keys preserve it.

For ordinary cells on a supplied acyclic graph, `ordinaryRows` produces one storage dictionary entry per reachable identity. It counts every root occurrence and every reference from each distinct reachable parent, with 32-bit positive counts and zero Merkle depth. It checks key width but assumes key identity and ordinary cell kind. This does not encode the dictionary trie or compute its root hash.

`trieNodes` sorts ordinary storage rows by their 256-bit keys, builds the binary dictionary and emits node bits in preorder. `labelCost` bounds the chosen encoding by each applicable label form. Successful builds preserve leaf count and have twice that many nodes minus one.

`readEncoded` proves all three emitted dictionary label forms decode to their exact prefix and remaining bits for any prefix fitting the available key width. `encodedUnique` gives unique decomposition at fixed width. The reader checks lengths and truncation but does not enforce canonical mode selection on external input or parse a whole dictionary.

For a structurally valid decoded storage trie with fixed key width and bounded leaf fields, `parseEncoded` recovers the tree from its preorder encoding and preserves any following nodes. `lookupIff` characterizes lookup by the complete labeled path including every branch bit. Missing paths give no value and hits are unique. The parser requires canonical labels and checks complete subtrees. Runtime errors for malformed inputs remain outside scope.

`checkedBuild` handles the empty dictionary separately. For nonempty input it decodes the constructed preorder nodes and compares every path and value to the sorted source rows. For any successful result, `checkedLookup` proves exact agreement with source membership for all 256-bit queries. `graphLookup` links this to reachable identities and incoming edge counts for ordinary cells.

`build256` proves that the raw trie builder succeeds with fuel 257 for every nonempty strictly increasing list of 256-bit keys. The first and last keys determine a differing bit within the remaining width, and each nonempty partition shares the higher bits for the next step.

`buildImage` relates raw construction to valid decoded trees and ordered leaf paths. `checkedTotal` proves successful checked construction for any input order with distinct 256-bit keys, 32-bit counts and 2-bit depth fields, including the empty dictionary. `ordinaryTotal` derives success and lookup equivalence for every successful ordinary graph enumeration. These results remove the earlier construction-success assumption. They do not establish root hashing or native implementation equivalence.

`StatTrie.root` folds ordinary level-zero dictionary cells with a supplied 256-bit digest function. It includes descriptor bytes, partial-byte padding, both big-endian depths and then both child digests. For valid tries of width at most 256 the nodes fit 1023 bits and depth is bounded by key width. `cellsEncode` connects the tree to the preorder serialization. Digest implementation and native correspondence remain external.
