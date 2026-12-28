# Round 13 · Variable-width cell graph encoding

The [Lean codec](check/cells/Cells.lean) takes an ordered graph of
level-zero records. The original compact profile omits stored hashes and uses generic
magic b5ee9c72, a single root at index zero, one-byte indices and offsets,
no absent records, index, cache flags or CRC. Forward references allow
sharing and each target decreases the remaining suffix length. Payloads
are already padded when the bit length is not byte-aligned.

For all graphs satisfying Profile, each encoded item fits in a byte and
decoding those bytes returns exactly the input records. This preserves
any deterministic observation of those records, including link identity.
The semantic theorem assumes a common observer. It does not prove an
implementation of hashing. Injectivity is for fixed ordered records,
without asserting unique graph order. The proof also rejects a truncated
advertised body. Record.valid only specifies structural bounds. The
model does not validate every exotic payload or require reachability
of every table row.

## Variable-width profile

Cells.Wide extends this structural round trip to one through four bytes
per index and one through eight per body size. Under fits, the widths
can hold the record count, ordered roots, references and total body
length. The proof composes big-endian words with arbitrary trailing
bytes, lists, descriptors, records and the entire envelope. It proves
the UInt8 round trip preserves both the ordered root indices and all
records. It also preserves any shared deterministic observation of them.
The structural theorem allows empty or disconnected tables and does
not imply that a client should accept every table that fits.

Rattle checks the descriptor, forward index, available byte predicate
and big-endian accumulator against AnTT. The byte update also proves
that division and remainder recover its two arguments.

The [cell controls](check/cells-negative.sh) make 30 temporary edits.
Fourteen target the exotic flag, forward links, available bytes, byte
accumulation, index offsets, cache entries, legacy roots, exotic layouts
and stored metadata. Nine change the metadata stride, two
slot calculations, three branch-key operations and three chain-weight
decisions. Three change the depth threshold, increment and selection
of the longest incoming path. Four change parity, the length of the
longest partial byte, the final mask or the refusal value. Each edit must fail its named postcondition before the
original implementation builds again.

## Minimum cell data in a complete frame

The [Rattle driver](cells_replay/src/main.rt) and [Lean oracle](check/cells/Oracle.lean)
check the declared cell-data size before processing records. For a positive
count `n` and reference width `w`, the minimum is `2*n + (n-1)*w` bytes.
Every record needs two descriptor bytes. The header rule discounts one
reference even when several roots are listed. Root indices, the offset
table and the checksum do not contribute to the declared size. This is a
necessary length condition. The parsers still check actual references,
consumption of the body and the zero absent count.

The six `Cells.Minimum` results relate this formula to `n*(2+w)-w`,
bound the product and subtraction for a positive 32-bit count and widths
through four, and show that it subsumes the two-descriptor-byte check.
The header theorem reads the four big-endian fields before any suffix.
The driver comparison covers the executable decision. The standalone
record round trips retain their existing domain.

The [boundary cases](check/cells/minimum.py) use two roots with either
two cells and no edge or three cells and one edge. Each of the 32 width
pairs and six framing modes has one case a byte short, one at the bound
and one a byte above it for each shape. Both replay tools reject all
384 short frames and reproduce the remaining 768 byte for byte. The native
gate checks ordered replies including both root hashes and the digest of
the normalized bytes. Eleven historical Rust binary digests, including
the frozen reader at `44ef2486`, admit all 384 short frames. Their
transcript is pinned separately. Readers with any other digest must
match the C++ transcript.

## Structural depth

The harness takes at most 65,535 bytes. It checks forward links,
root indices, completion bits, nonempty tables and a maximum depth of
1,024. It preserves widths and order even when clients normalize them.
All records count toward the depth bound, including disconnected records.

Cells.Depth flattens every reference in table order, retaining duplicates.
For a table of n records with at most four references each, the list has
at most 4n entries. The forward pass starts every height at zero. An
edge from i to j raises the height of j to the larger of its old height
and the height of i plus one. Reversing the list and swapping each edge
gives the backward pass. This pass propagates child depths to parents.

Lean proves the two array scans give the same acceptance decision for
every natural bound on strictly forward, in-range tables. An overlong
edge stops a scan immediately. The proof uses a height assignment that
strictly increases along every edge. A scan gives the least such
assignment. Subtracting it from the bound gives an assignment for the
opposite direction. For ordinary records, the backward result at each
index is exactly the depth returned by Cells.Roots.observe with n steps
of fuel and any deterministic digest function. The executable scans
avoid expanding shared subgraphs. The proof of depth does not bound
the cost of recursively building nested representations.

Rattle verifies the [single-edge update](cells/src/lib.rt) against
AnTT. Zero means refusal, distinct from every successful edge height.
[The bridge](BRIDGE.md) checks the same expression in Lean. The driver
uses this update on each validated reference. Its traversal is tested
against the scans and still lacks a general implementation proof.

The [Lean suffix reader](check/cells/Cells.lean) traverses records
backwards. For an ordinary table with forward, in-range references,
Cells.Graph proves that every child lookup at position `n-1-j` is in
bounds and reads the exact depth of record `j`. Rejection persists
after the first depth above the limit. This reader and the two edge
scans agree for any limit. The ordinary depth theorem does not describe
virtual depths for exotic cells or native hashing.

The 48 shared-path examples use chains of 1,023, 1,024 or 1,025 edges.
Each root also refers directly to record 2, 3, 64 or 1,023, with four
ordered lists including repeated references. The path reaching that
record later must replace the shorter path. The first two lengths pass
and the last fails in both models and each native reader.

## Indexed and checksummed envelopes

Cells.Frame covers generic headers with an optional cumulative end
offset per cell, optional CRC32C, or both. For each pair of flags and
widths satisfying the structural preconditions, the parser recovers
the ordered roots and records. exactFrame also proves that successful
parsing implies equality with the regenerated envelope. The index length
is the number of cells times the offset width. The byte theorem covers
all four framing modes after conversion to UInt8. For the unframed
profile the earlier theorem still applies. Both directions use the same checksum definition. The check
value for ASCII 123456789 is e3069283, serialized least significant
byte first. The check value and native tests are evidence for the CRC
algorithm, separate from the structural proof.

The Rattle index contract compares the full u64 offset to the distance
from body start to record end and bounds accepted offsets. It avoids
adding an untrusted offset to a machine address. CRC32C and table
iteration in the driver are tested outside the pure contracts. The
64-bit replay host bounds all header arithmetic from u32 counts.

## Indexed cache flags

Cells.Cache counts every occurrence of each index among roots and child
references, including repeated occurrences in one record. Each stored
offset is twice the cumulative byte length plus one if the count exceeds
one. The parser checks representability before comparing the table.
Lean proves flag and offset recovery, index length, exact regeneration,
and round trips through UInt8 with and without CRC. These theorems
require the ordered records to fit and all encoded offsets to fit the
chosen width. The list-based count in Lean is quadratic in the worst
case. It serves as an offline oracle.

Rattle counts roots first and then references during the forward scan.
When a cell ends, no later cell can refer to it. The 65,535-byte input cap
bounds the number of references and the doubled offsets. The pure
contract proves the entry formula and offset recovery. Counting and
matching in the replay driver are checked by examples.

## Earlier indexed formats and reserved bits

The tags 68ff65f3 and acc3a728 imply an index, with the latter also
requiring CRC32C. The low three bits select a width of 1 through 4, with
exactly one root, and no root list. The implicit root has index zero.
The Lean parser inserts a zero index only for scanning, then compares
the full regenerated original frame. The seven Legacy theorems include
the implicit-root property and a round trip through UInt8. The Rattle
driver skips the list entirely. The pure contract checks the root count.

For generic BOCs, the clients ignore the two reserved bits between
cache and width. The replay drivers preserve those bits in the original
envelope and include them when checking CRC32C. The Lean oracle clears
them for the structural parser and verifies the restored frame. This
adaptation is tested separately from the framing theorems.

For indexed legacy inputs, all five high bits are preserved under
CRC32C. Legacy.decodeFrame recovers the width and offset size from
the envelope for each fixed tag and returns the original records.
The UInt8 theorem requires high < 32. The tag decision itself remains
in the runner. Historical Rust readers used the full width byte.
[RTOS #335](https://github.com/tosnetwork/rtos/pull/335) aligns the
two legacy tags with the C++ reader. Tree 1667abd3 has its own
locked executor and codec pins.

## Native scope

The 49 compact examples include ordinary records up to 1,023 bits, a
library reference, shared children, malformed links and truncations.
The 72 extra examples cover all 32 width pairs, root order and repetition,
deep chains (255, 256, 1,023, 1,024 and 1,025), bad indices, an oversized
body length and truncated wide headers and records. A further 139 examples include
all four framing modes at every width pair with a nonzero child link,
eight altered CRC bytes and two wrong offsets plus a wrapped body size. In these cases request
the same framing flags for native reserialization. Another 138 cases
exercise cache flags at every width pair with repeated edges, optional
duplicate roots and optional CRC. They include eight wrong flags (with
checksums recomputed when enabled), missing index and a doubled offset
that does not fit. For cache inputs request plain mode on output and
check the minimal two-record encoding, including root multiplicity.
For all 128 valid cache inputs also request mode 17 or 19 and compare
the minimal cache envelope with the same checksum setting.
Add 64 legacy frames over all width pairs, seven invalid legacy frames,
18 generic frames with reserved bits and six stale checksums. Native
output mode zero removes the legacy framing and reserved bits.
Add 1,984 legacy inputs with nonzero high bits, 992 stale checksums
and 256 invalid low widths. The historical Rust binary hashes listed
in OLD_WIDTH_READERS must reproduce exactly 1,984 BOC rejections
on those valid inputs. This is a recorded disagreement. The separate
Merkle disagreement below also has an exact historical inventory.
Every new Rust binary must match C++ on all cases.
Add 296 level-zero special records. Both drivers reject an empty tag,
unknown tags, pruned branches requiring a nonzero mask, partial bytes,
and wrong lengths or reference counts. For library, Merkle proof and
Merkle update the pairs (bits, references) must be (264, 0), (280, 1)
and (552, 2) respectively. Lean proves the byte and bit criteria agree
on special records and compact round trips preserve the layout verdict.
The checked Rattle function receives the decoded tag, bit and reference
counts. The valid update fixture uses two references to the same leaf.

The Merkle check adds 106 raw inputs. It covers a nested proof and
an update with distinct child depths, one change at every byte of
each embedded hash and depth, and swapped hash or depth groups.
C++ rejects all 104 inconsistent records. The exact old Rust binaries
in OLD_MERKLE_READERS accept them. Check the complete historical
outcome including the reserialized digest and root, separately from
the 1,984 legacy width disagreements.

For these Merkle records, the Python observer computes one 32-byte
digest and two big-endian depth bytes per record in table order.
The harness appends them after a non-byte separator (257) only to
the model arguments. Native tools receive the original BOC. Lean and
Rattle follow each forward link to look up the child, checking hashes
before the grouped depths in the payload. Missing, short, long and
altered observations give 16 additional model refusals. Lean proves
field agreement and both reference positions. AnTT checks the Rattle
byte and depth comparison. The mapping of offsets in the Rattle loop
and the Python observer remain trusted and tested. A successful
Merkle check is conditional on correct external observations.

## Special payloads and child observations

[Cells.Special](check/cells/Cells.lean) models each supplied observation
as exactly 32 digest bytes and a depth below 65,536. It proves lookup
in the flat 34-byte table, refusal of missing slots, and equivalence of
the big-endian number comparison with comparing two depth bytes. Given
a complete tagged payload, its byte extent and partial-byte flag, the
layout test is equivalent to checking the bit length and reference
count. A library reference takes 32 bytes after the tag. A Merkle proof
requires the selected child's exact digest and depth. An update requires
both selected digests followed by both depths in reference order.
Repeated references are permitted. Swapping the complete observations
in the update succeeds precisely when those observations are equal.

For fitting frames, writing then reading preserves this verdict when
the same observation table is supplied. The proof checks the table
length against the row count. It assumes correct observations and
does not compute a digest or validate a virtualized child.

[The excerpt replay](check/cells/special.py) compiles the C++ library,
proof and update checks, the Rust layout checks, both observation paths
of the Rust BOC reader, and the Rust builder's proof and update checks.
For libraries the third Rust result reuses the layout check. Inputs
supply parsed tags 2, 3 or 4, exact bit lengths and ordered child
observations. The adapters model C++ depth loading, zero level masks,
status handling and successful child access. They omit subsequent
depth propagation and limits. Values through 65,535 exercise field
comparison only. These cases make no claim about whole-cell admission
at such depths.

All four results and Lean agree with expected decisions on 19,046 rows.
15,240 cover every length from 8 through 1,023 bits and every arity
from zero through four for each tag. Another 66 valid rows exercise
different depths, both child orders and repeated references. Flipping
the high bit at each digest and depth byte generates 3,740 refusals.
The size sweep contributes three additional matches. Five C++ and six
Rust edits must disagree on the intended paths and the original
excerpts must then match again.

## Admission of complete level-zero graphs

[Cells.Admit](check/cells/Cells.lean) checks a supplied table by
recomputing each row from its referenced observations. Each representation
includes the descriptors with the original special and partial-byte flags,
the payload, all child depths in big-endian order, then all child digests.
The row depth is zero at a leaf and one above the largest child depth
otherwise. For a fixed deterministic digest function, induction on the
remaining suffix proves uniqueness of the checked table on forward graphs.

The depth scans depend only on references. Clearing the special flags for
that argument extends their agreement to mixed tables. The original flags
still govern layout, field checks and representation bytes. The theorem
`certifiedIff` characterizes successful reading for a specified frame kind,
checksum setting and widths. It requires a consistent table, a nonempty
list of in-range roots, forward references, complete payloads, matching
special fields and the depth bound on **every** row. The result follows
root order, including duplicates. The digest function is a parameter.
This statement does not cover higher levels, pruned or virtual cells,
or prove that a native reader implements the model.

[Admission.lean](check/cells/Admission.lean) reads each frame, checks the
table shape and admission verdict, and emits the root observations and
per-row representation inputs. [The replay](check/cells/admission.py)
uses Python SHA-256 on these inputs, checks all 8,586 observations and
requires agreement with an independent traversal. Three changed table
entries must fail comparison. The executable accepts up to 1,026 rows
and checks a depth limit of 1,024.

The 192 distinct frames contain a library, an optional ordinary chain,
an inner proof and either an outer proof or an update sharing that proof.
Depths 2, 3 and 7 use six envelopes and edits to either embedded digest
or depth, with observations recomputed through the root. Depths 254–256
and 1,023–1,025 use plain frames. Rattle and current native codecs agree
on 46 successes, 144 field refusals and two depth refusals. The pinned
historical Rust readers predating the field checks must accept those 144
extra frames. On the successes, the storage and compression adapters check
root depth and digest, improved packet identity and 368 cross-client decodes
across both packet formats.

## Computing the table and roots during decoding

[Cells.Derived](check/cells/Cells.lean) reads a frame without a caller
supplied observation table. Given the format, checksum setting, field
widths, depth limit and digest function, it builds observations once
from the last row to the first. A reference to row `j` from row `i`
uses position `j - (i + 1)` of the completed suffix. Every referenced row
must be strictly later and within the table. Invalid references cause
rejection even if a placeholder value was used during computation.

`equivalence` and `refused` relate successful output and refusal to all
possible supplied tables in the previous check. On a forward graph,
a function returning 32 bytes for every input admits a consistent table
exactly when every depth fits two bytes. For byte inputs, legal widths,
such a function and a limit below 65,536, `wireIff` characterizes success
by the exact serialized bytes of a fitting table and its admission
conditions. Rewriting a successful frame with any other fitting envelope
preserves its ordered root results. This does not establish a preferred
envelope or canonical ordering of special cells.

The executable uses a finite dictionary keyed by representation bytes.
It builds that dictionary from the previous transcript, checks duplicate
keys for agreement, and returns an empty list for an absent input.
Python independently verifies every digest against SHA-256. The Lean
proofs show that agreement on the actual inputs suffices to reproduce
the table and that an absent digest used in a row prevents acceptance.
This tests the digest interface without implementing SHA-256 in Lean.
The list model permits linear indexing per reference. The proof makes
no bound on native running time.

For all 192 frames the derived observations must match the transcript
and the derived result must match the prior check. On the 36 accepted
frames of at most eight rows, Lean also rewrites the root list to the
last row followed by the first row twice. Python checks all three
returned depths and digests. Lean must refuse the rewritten frame after
removing its last byte or omitting the first row's digest from the
dictionary. These additional root lists and refusals exercise the model
only. Native and Rattle checks still use the original frames.

## Sharing and splitting mixed graphs

[Cells.Mixed](check/cells/Cells.lean) relates any two forward level-zero
tables with equal ordered root trees. It retains the special and partial
flags, payload bytes and every ordered child occurrence. Matching trees
give identical representation inputs, depths and computed digests under
any common deterministic digest function. Checked tables also agree on
each matching row's embedded fields and completion bit.

If every destination row has an equal tree in the source, acceptance
transfers from source to destination with exactly the same ordered
observations. The coverage condition follows from equal root trees
when every destination row is reachable. Coverage in **both** directions
makes the decoder results equal, including refusals. The two envelopes,
widths and sharing patterns may differ. An explicit counterexample
`extraRow` shows why equal root trees alone do not suffice. Appending
an unreachable malformed row preserves the root tree and changes success
to refusal. The checker compares trees directly, never inferring tree
equality from equal digests. Its expansion may be exponential. The
[replay driver](check/cells/Pairs.lean) caps inputs at five rows.

[The 72 triples](check/cells/mixed.py) cover two five-row expansions
and their three-row compact form. One root references parents 1, 1, 2
and the other references parents 1, 2, 2. The parents are equal proofs
or updates on separately stored library references. No single map of
parent slots explains either expansion in terms of the other. The
driver checks all three pairings, a changed root and an unmatched
unreachable row. The frame corpus varies the partial-byte flag, six
envelopes and the embedded child digest or depth.

For the 216 distinct inputs, Lean checks 936 observations and Rattle
checks admission. Current codecs accept 72 and reject 144 damaged
frames. Historical readers predating the child checks also accept
the damaged inputs. For each accepted result the native comparison
requires the compact form's root, canonical flag relative to the
original input and digest of the compact serialization. The 72 valid
inputs also traverse storage and 576 compressed decodes. Compact bytes
are predicted for these shapes only. The general proof guarantees
preservation under the stated relation, without choosing a canonical
order for arbitrary mixed graphs.

## Canonical order on projected state subgraphs

[Cells.Index](check/cells/Cells.lean) gives an alternative implementation
of the ordinary graph encoder. If the child-first traversal produces
distinct records in reverse postorder, every structural representative
is its own slot. The proof shows that merging then leaves all rows,
references and root occurrences unchanged. A duplicate triggers the
existing structural merger. An array holds the current traversal weights
and retains a fallback function for reads outside the array. Lean proves
that each update and all three passes implement the existing weight
functions, including the ordered treatment of repeated references.

For every forward ordinary table with nonempty in-range roots the two
encoders produce the same bytes. With a fitting envelope the output
reads back as the canonical table. Successful level-zero decoding of
the source implies identical ordered observations after encoding.
When all source rows are reachable, the equality includes refusals.

[The state replay](check/cells/states.py) uses the pinned R14 projection
of 366 block contexts. Among 25,926 structurally interned records,
9,153 root subgraphs contain ordinary cells throughout. All 1,403 that
encounter at least one repeated reference are retained. Each is emitted
as a single-root plain frame in descending original slot order, preserving
child order and payloads. These frames reconstruct subgraphs from the
state projection. They need not have the byte order of the original
block. Row counts overlap across subgraphs.

The resulting corpus spans 247,171 rows, 67,096 repeated references
and up to 288 rows per graph. Encoding changed 1,391 frames.
The Lean driver checks the ordinary,
forward, rooted and distinct postorder conditions. Python recomputes
the original and reordered root depth and digest, checks them against
the state record and pins the ordered transcript. Each selected native
codec must agree on the root digest, canonical flag and digest of the
predicted serialization. No inference about arbitrary native ordering,
higher masks or the contents of pruned branches follows. This replay
requires both the native tools and BLOCK_LOG. The private evidence
gate rejects a missing receipt.

## Pruned branches and shifted proof levels

[Cells.Levels](check/cells/Cells.lean) compares two ways to process
the four possible observation levels. Each set bit of the three-bit
mask separates adjacent levels. Selecting the lower endpoint of each
occupied interval and filling from its upper endpoint give the same
slot. For a Merkle proof the parent mask shifts right. Both traversals
use the same restricted descriptor and child observation one level
higher, including when the index saturates at level three. The sweeps
agree for any common digest function. The first round uses the original
proof payload. Subsequent rounds reuse the prior digest and retain the
original length descriptor.

An anchor stores a digest and a two-byte depth for each set bit. Its
last slot contains the computed representation digest and depth zero.
For masks 1 through 7, the minimum number of proof wrappers that
produces mask zero is the highest set bit's position, counting from
one. The resulting root depth equals this wrapper count. For a source
slot ending at level i the largest observed depth is the stored depth
plus the smaller of i and the wrapper count. Checking those maxima
is equivalent to testing the depth limit at every layer.

[The replay](check/cells/levels.py) builds 47 chains covering every
nonzero mask, including sparse masks. It varies one stored depth at a
time across zero, the last permitted value, its successor and direct
overflow. The [Lean driver](check/cells/Layers.lean) checks all
observations using supplied representation-to-digest pairs. Python
computes SHA-256 over those representations and checks the entire
transcript. Three altered final digests must change the result.

Six envelopes give 282 distinct native frames. The selected codecs
must accept 186 and refuse 96. Successful inputs also exercise storage
and 1,488 cross-client decompressions. Lean operates on projected
branch fields. This test does not extend the Rattle frame parser or
the level-zero admission theorem to arbitrary exotic graphs. It does
not open a pruned commitment or model virtualization, multiple child
masks, stored hash metadata or higher-level root acceptance.

## Stateless compressed envelopes

[Envelope](check/cells/Cells.lean) dispatches tags 0 and 1 under the
readers’ 65,536-byte limit and rejects other tags without a predecessor.
For tag 0 the declared size bounds the expanded body. For tag 1 it must
match exactly. The improved header parser recovers the root list in
order, including duplicates, the node count and the remaining bytes.
For any byte stream, success is equivalent to the exact header layout
and count and index constraints. In particular the two count words and
four bytes per root reduce the effective root ceiling from 16,384 to
16,382 even before reading the graph.

The proofs factor out the block decoder. They also instantiate it for
one canonical LZ4 final literal sequence with no matches and at most one
length extension, covering lengths 0 through 269. Both envelope modes
require nonempty output. [Replay](check/cells/compressed.py) passes the
same 67 packets through Lean and both pinned native readers. The 26
valid packets compare ordered root depths and hashes, including a
baseline declaration of 65,536. The other 41 require a reported native
error with no output. They cover short size words, missing literal data,
length mismatches, unknown or stateful tags, short improved headers and
invalid counts and indexes. The tests compare final verdicts without
equating failure stages. Header acceptance alone leaves the graph
unchecked. Full native LZ4 equivalence, the separate precheck API and
stateful decompression remain open.

## Independent LZ4 blocks

[LZ.decodes](check/cells/Cells.lean) characterizes success on an arbitrary
byte list with a given output bound. The input must encode a sequence
of literal runs and matches followed by a final literal run. Each
positive little-endian distance must fit the available history. Both
length fields allow any number of 255 extension bytes. The last low
nibble is ignored. The output must be the resulting expansion and fit
the bound. Every match checks its end before copying. LZ.previous proves
that each output byte equals the byte at the given distance, including
when that byte was itself copied in this match.

For baseline packets LZ.observations passes the expanded bytes to the
mixed-level frame reader with the same ordered observations. For
improved packets LZ.shape connects direct proof and update layouts up to
the 65,536-byte bound to graph admission. LZ.exactSize requires equality
with the declared size for that mode.

[Replay](check/cells/lz_blocks.py) walks 4,680 packets from the two
native producers byte by byte. There are 2,316 matches including 2,308
overlaps. Lean compares all 120 distinct expanded packet cases with
this separate computation. On generated inputs each native reader also
checks 136 baseline successes and 76 baseline refusals, including short offsets,
truncated extensions and insufficient declared space. The improved
cases use matched proof and update chains at depths 71, 128, 140, 267
and 512. Each reader checks 10 successes and rejects 20 altered child
commitments and eight incomplete or invalid improved blocks. Lean compares each chain with a supplied observation table.

The block model has no dictionary. It describes byte expansion and
excludes implementation-specific trailing literal and last-match
distance-to-end requirements. It does not assert that the native
libraries accept every modeled sequence, that compressed bytes are
unique, or that a successful improved header proves graph validity.

## Reverse storage windows

The seekable Rust reader checks file layout before it loads cells from
the last record to the first. [Window](check/cells/Cells.lean) models
the size checks given the lengths computed by the descriptor parser and
any index with the cache bit already removed. It characterizes acceptance
by exact total size, lengths in 2–282 and matching cumulative ends. The
282-byte ceiling includes two descriptors, four stored hash and depth
pairs, 128 data bytes and four 4-byte references. It is a buffer bound.
Some lengths and field combinations do not describe legal cells.

For an immutable byte list and successful reads, the reverse pass recovers
every original slice. The proof covers both a reused window and a refill
clamped to the start of the cell area, with a 65,536-byte limit. It also
recovers the level-zero `Marked` records, including stored metadata, in
reverse order at reference widths up to four.

[Replay](check/cells/window.py) extracts the constant, initial window,
reverse loop and seek, read and slice expressions from bb4349ba
`block/src/boc.rs`. It compares 19,905 windows and slice offsets on
33 synthetic layouts against Lean. Rust additionally compares every byte
with an independent direct slice of the generated source. Three edits
must change the transcript and the original must pass. Lean checks
indexed and unindexed sizes and four refusals per layout. This exercise
omits interruption, mutable files, I/O errors, header and descriptor
parsing, reachability, CRC and storage callbacks. The existing full
reader tests cover valid small bags separately.

## Reachability before storage

[Reached](check/cells/Cells.lean) projects the seekable reader’s forward
bitmap pass. Root slots are marked before scanning the descriptors.
When the current slot is clear, the reader refuses before marking that
cell’s children. For forward references within the table, Lean proves
that the first refusal identifies the least index unreachable from any
root, and that a complete scan succeeds exactly when every cell is
reachable. In-range roots and children fit in the allocated array of
64-bit words, including a partial final word.

The projected preflight combines this condition with the size checks
above. For a table of valid level-zero records with encoded lengths and
matching index, only reachability remains to be checked in this
projection. Success recovers the records in reverse order. The proofs
assume decoded links, legal root indexes and immutable input. They do
not decide CRC, header validity, Merkle fields or callbacks.

[Replay](check/cells/reached.py) extracts the Rust bitmap allocation,
root marking, membership test and child marking from bb4349ba. Lean,
Rust and a separate graph traversal compare the first unreachable
index or the table length on success. The 32,823 layouts comprise every
forward edge subset and nonempty root subset through five vertices,
plus repeated roots and children and split chains on word boundaries.
Four edits to bit selection, repeated marks, child and root traversal
must change the specified number of results before restoration.

## Level-zero metadata recomputation

[Recompute](check/cells/Cells.lean) builds the child observations from the
records alone, starting at the last cell. At each row it compares any
stored hash and depth with the reconstructed pair before a parent can
use that row. The reverse pass succeeds exactly when all present entries
agree. Lean connects this result to the marked frame parser, the
reachability scan and the existing unmarked admission check. A successful
file read therefore gives the same ordered root observations as the
underlying graph. The digest function is a parameter.

[Replay](check/cells/recompute.py) compares all representation inputs
against an independent Python construction and uses a finite digest table
for Lean. Of 744 frames with optional metadata, 48 pass. Cases include
proof and update chains, omitted and partial metadata, corrupt digest
or depth bytes and a parent and child that agree on an incorrect claim.
Both native readers process the 48 valid frames and return matching roots.

The Rust excerpt checks 1,260 rows, including 150 erroneous stored
entries. It uses the production code for removing metadata and comparing
reconstructed observations, with a level-zero mask and a supplied
representation result. Four deliberate changes must affect the exact
expected counts. This comparison tests the guard directly. It makes no
claim that malformed frames reach it through every API. Multi-level
cells, lazy loading and cache-bit frames remain outside this projection.

## Compressed Merkle children

[Direct](check/cells/Cells.lean) continues the stateless tag-1 parser
through a specific graph and its root. A proof or a repeated-child update
points at a proof, followed by a chain of empty ordinary records and a
library leaf. All edges use the direct successor bit. The proofs cover
bit order and alignment, field boundaries, the exact inverse on this
canonical packet subset, graph admission and the ordered child hash and
depth checks. With one final literal sequence and at most one extension
byte, at most 68 ordinary nodes fit under a proof and 52 under an update.

[Replay](check/cells/direct.py) sends the complete packets to both pinned
native decompressors. For every representable chain length it compares
the ordered depth and digest on success and requires rejection of
changed child hashes or depths. There are 122 valid packets and 594
invalid packets. Each incorrect field is in a structurally intact
compressed graph. The test uses independently computed representation
inputs and supplies digest values to Lean. The byte inverse is limited
to the selected canonical representation. General compressed graph
layouts and predecessor states remain open.

## Non-direct improved edges

[Delta.roundTrip](check/cells/Cells.lean) works from an ordered list
of reference slots, their source ranks and valid forward destinations.
At any starting bit position it recovers every edge, the intervening
payload bits of known length and an arbitrary suffix. The encoding
includes direct flags, implicit tail destinations, all three width
decisions and zero padding. Successful parsing implies that every
reference is forward and in range. At a fixed position each encoded
edge uses the shortest admitted field for its target. This property
is local because field lengths affect later alignment. At most 21
delta bits are needed per edge within the protocol node bound.

Delta.packetRead also connects the byte and bit representations for
one-root improved packets of ordinary nodes with empty payloads.
It reads the LZ4 packet, repeated descriptors, flags and deltas.
The theorem assumes the given topological ranks, legal reference
counts, size bound and a block expanding to those bytes. It establishes
the edges before depth checks and graph construction.

[Replay](check/cells/deltas.py) checks widths 1 through 20, all eight
starting offsets, continuation bits and short inputs. It also reads
the graph section and full packet separately on branching graphs
of up to 512 nodes. Counts include 78 short, 17 compact and 49 full
fields in the generated canonical set. Both readers verify ordered
root observations on 89 distinct packets, including 17 longer encodings
of compact fields. Both refuse 99 distinct truncated or out-of-range
packets. These checks do not generalize the whole improved packet
proof to arbitrary descriptor types, payloads or previous states.

## Variable payloads in improved packets

[Segment.packetRead](check/cells/Cells.lean) joins LZ4 expansion,
the improved header, two-byte descriptors, edge flags and deltas,
alignment and payload extraction. For ordinary and tag-one special
descriptors it recovers the ordered roots, descriptors, bit strings
and edges from a block expanding to the specified representation.
It assumes fitting counts, legal ordered reference slots, a valid
header and a body of at most 65,536 bytes.

Below 128 bits the initial remainder precedes the graph deltas and
the remaining whole bytes follow alignment. Longer payloads start
with up to seven zero bits and a one-bit marker. The zero length
code denotes a 1,024-bit field including padding and marker.
Segment.existsWire proves an octet representation exists for the
combined section. Segment.sound requires forward edges in range and
bounds each decoded payload to 1,023 bits. The parser requires exact
section consumption and does not require the shortest length code.

[Replay](check/cells/segments.py) tests every payload length from 0
through 1,023 and 64 branching cases with repeated children and
ordinary or library leaves. Lean checks every payload bit and ordered
edge. Both native readers check root depths and digests computed from
the corresponding ordinary BOC representation. Each rejects 42
distinct malformed packets, including missing markers, extra bytes,
truncation and invalid reference counts.

This is a representation theorem before special-cell admission,
depth checks and native root construction. Pruned descriptors,
depth-balance elision, predecessor-dependent reads and the choice
of topological order remain outside this theorem.

## Combining child level masks

[Union](check/cells/Cells.lean) takes the bitwise union of the child
masks. Ordinary parents use that mask directly. A Merkle update shifts
it right once. Each child may omit different levels. The proof shows
that either endpoint of each occupied parent interval selects the same
child slot and restricted descriptor. Both sweeps thus produce the same
observations for any common digest function. The update uses the
children’s initial digests followed by their depths in its payload.
The representation input appends depths before digests. With up to four
children and a payload or prior digest of at most 128 bytes this input
fits in 266 bytes.

The depth theorem covers each parent level and every subsequent proof
wrapper. [Replay](check/cells/unions.py) uses all 49 ordered pairs of
nonzero masks with both parent kinds, plus three and four ordinary
children. One anchor at a time is raised to depth 1,024. Some updates
shift past this value. The driver compares each observation with Python
using a finite digest table. The codecs compare exact normal bytes and
root digests in six envelopes. Accepted inputs also exercise full
storage and compressed reads. The projected proofs assume valid anchor
observations. They do not model virtualization or an unrestricted
mixed-level graph parser.

## Complete mixed-level frames

[Layered](check/cells/Cells.lean) reads a whole generic BOC. Each
first descriptor supplies its three mask bits, metadata flag, kind
and reference count. Each stored table takes 34 bytes per significant
slot, including the final slot on a pruned branch. The payload has
its own completion rule. Optional index and cache entries use the end
of each row and the number of incoming references including roots.
The parser compares the regenerated frame, including CRC when present.

For widths 1–4 and 1–8 with fitting counts, offsets and references,
`roundtrip` and `accepted` reduce loading an encoded table to its
projected graph decision. `readExact` recovers the exact encoding
after success. On any list of mixed cells, `exactSlot` shows that
physical children resolve in order to strictly later rows, including
repeated references. `checked` requires every visible depth to fit and
every stored field to match. `rejectStored` proves that replacing one
row's fields by any different nonempty table fails regardless of the
prefix. `fullAgreement` includes refusal and ordered zero-mask roots.
Both sweeps share the layout and parser. They differ in how they
select endpoints of each level interval.

[Stored table replacement](check/cells/Overlay.lean) covers changes to
any number of rows at once. Starting from an accepted byte stream, each
row may omit its table or store the full reconstructed table. The writer
retains the reference width and uses eight-byte offsets. Ordered root
indices, resolved children and canonical bytes remain unchanged. For
structurally valid replacements, semantic loading fails exactly when
some nonempty replacement differs from the reconstructed table. The
hash function remains an input and the proof preserves row order.

The same module checks groups of rows with equal observed names against
their last representatives in reverse postorder. The check holds exactly
when reachable rows sharing a name expand to equal trees. If it holds,
grouping by the observed name produces the structural numbering. Otherwise
the model falls back to structural comparison. The resulting bytes agree
with `Normal.fastBytes` in either case. This does not establish that a
native writer performs the check or uses this fallback.

[Replay](check/cells/layered_graph.py) tests all seven branch masks
under shared ordinary and proof parents, a library, an update and any
proof wrappers needed to reduce the root mask. For 336 frames Lean
checks every observation against a Python calculation with fixed
representation-to-digest pairs. The codecs report the expected root
and digest of the unmarked normal encoding. Full storage and two
compressed formats give 2,688 cross-decodes. A further 182 inputs
alter one hash or depth at each possible stored slot. The Lean driver
also requires the graph without those fields to succeed. The historical
Rust pins listed in `OLD_PRUNED` reject 168 otherwise valid inputs
carrying a marked pruned cell. The replay checks those refusals
separately. The correction in 817db5ca matches the C++ size rule.

## Canonical order for mixed-level frames

[Normal](check/cells/Cells.lean) uses the ordinary graph sorter with a
synthetic label. The label preserves the level mask, special bit, odd
bit and payload. It omits the stored table after the reader has checked
it. Synthetic labels are never passed to the byte writer. The ordered
children, including repetitions, participate in the structural key.

The proof connects each accepted row with the observations of its
ordered children. Equal expanded subtrees then have the same complete
level table, by induction on forward references. Every target row has
a source witness because the canonical graph is reachable. This
allows the target to merge duplicates and drop unreachable input
rows while preserving the entire ordered root list. A second
normalization leaves the result unchanged.

For an accepted generic byte frame, `Normal.source` recovers the size
and layout constraints. Each output record without metadata uses at
most 146 bytes with four four-byte references. The record count cannot
grow. Both the ordinary and cache offsets fit the selected widths.
`Normal.replay` changes output mode, reopens the result using the
opposite level traversal and preserves all root observations.
`Normal.exactBytes` equates structural equality of the ordered forest
with equality of the canonical bytes at a fixed output mode. No
inference about input equality follows from equality of digests alone.

[The driver](check/cells/normalize.py) compares all seven branch masks
with a second, different mask. Two layouts use split or shared physical
children. Two metadata choices multiply these into four inputs per
output. Repeated references also exercise the traversal weight limit.
Each group uses three roots, including equivalent or repeated slots.
The tests permute the roots and switch indexing, CRC and cache bits.
Python checks all ordered root hashes and depths. The native codec
receipts must match the digest of the Lean output bytes on the original
and normalized frames. Historical Rust pins reject 280 originals with
marked pruned cells and must accept every normalized output.
The replay checks the fixed digest interface on these inputs. Native
content interning and the structural proof use different identities,
so their agreement for arbitrary byte inputs remains conditional on
equal identity decisions.

## Prefixes of complete mixed-level frames

[Prefixes](check/cells/Prefixes.lean) proves that the three boundary
readers reject every proper prefix of a successfully loaded mixed-level
frame at its declared widths and flags. This covers cuts inside the
header, body, optional index and checksum. Even with other widths,
flags, observation functions or depth limits, neither whole-frame
sweep can load a proper prefix as a complete frame.

The bound for R roots and N rows is 30 + 4R + 290N bytes. Every fitting
frame occupies fewer than 2^41 bytes. This supplies the length premise
for the checked 64-bit endpoint calculation. The bound covers encoded
bytes and excludes temporary memory and traversal work.

For a fitting frame of bytes, an empty root list, an out-of-range root,
or any backward, self or out-of-range child reference causes all three
readers to reject every prefix, including the full frame. The grouped
encoding with structural fallback has legal references and preserves
ordered root observations at full length. The proofs concern the Lean
readers and leave native implementation correspondence open.

## Generic header limits

[Prefixes](check/cells/Prefixes.lean) also decodes the generic magic,
three flags, widths, counts, zero absent count, body length and ordered
root indices of a frame loaded by either mixed-level sweep. Appending
any suffix leaves the root table and the first frame's declared length
unchanged. The model returns the remaining input at the index offset.

For these frames, the combined C++ and Rust header predicates reduce
to three conditions. The cell count fits a positive signed 32-bit
integer, the root count is at most 16,384, and the body meets the
minimum above. The proof derives the Rust upper bound of 266 + 4w
bytes per cell from descriptor, metadata, payload and reference lengths.
It derives the C++ total data limit from the signed count bound.

These predicates model the default root limits and a 64-bit host.
They include the root index check that C++ performs after parsing
the fixed header. They do not model checksum verification, allocation,
error order, nonzero absent counts, legacy headers or full native reads.

## Indexed cell boundaries

For any generic indexed frame accepted by either mixed-level sweep,
[Prefixes.indexed](check/cells/Prefixes.lean) starts at the cursor
after the roots, reads exactly one offset word per cell and recovers
the body. The ordinary scan leaves the optional checksum and any
appended suffix. Reading the bounded intervals between adjacent
offsets returns the same cells. Every interval has at least two bytes
and contains exactly one complete record. The last end is the declared
body length.

A separate stream check computes each end from the decrease in unread
bytes. On that fixed body it accepts exactly the decoded table. With
cache bits, the low bit records whether the index occurs more than once
among all roots and child references, including repeated roots. This
uniqueness concerns table words for a fixed frame. It does not establish
general native reader equivalence or bound allocation and execution time.

## Indexed reads and canonical writeback

[Prefixes.agree](check/cells/Prefixes.lean) starts with an arbitrary
byte sequence and a decoded list of index words. With the declared
extent bounded by the available input, reading exact intervals and
checking the cache markers accepts the same records as scanning forward
and comparing each recorded end. The proof recovers each consumed byte,
including stored hashes and depths. It applies before graph validation
and allows an unread suffix. The explicit extent check matters because
taking three bytes from a two-byte list returns only those two bytes.
[Prefixes.short](check/cells/Prefixes.lean) exhibits this case.

For an isolated cell body, representable fields and successful graph
evaluation, [Prefixes.writeback](check/cells/Prefixes.lean) rebuilds
the generic indexed frame with its optional checksum. Either sweep
recovers the ordered roots. Canonical output with a legal choice of
index, checksum and cache flags preserves those observations and is
byte-stable on a second write. The theorem starts after header and
index decoding. It does not validate an incoming checksum or establish
the native implementation's behavior on every input.

## Generic input and canonical output

[Prefixes.convert](check/cells/Prefixes.lean) starts with the bytes of
one generic frame. It reads the flags and both widths from the header,
checks the exact frame including any index and checksum, evaluates the
graph and emits canonical indexed bytes with cache bits and CRC32C.

For byte-valued input, [characterize](check/cells/Prefixes.lean) gives
both directions of the correspondence to either model sweep. No prior
successful graph evaluation or witness to the input widths is needed.
[certified](check/cells/Prefixes.lean) recovers the precise input frame,
the reader size conditions and valid forward references from success.
[stable](check/cells/Prefixes.lean) feeds the emitted bytes into the
same reader and recovers both the ordered root observations and exactly
the same output. Strict prefixes of successful inputs and representable
frames with illegal references are rejected.

These results use a shared deterministic hash function and depth bound.
Native header policies, memory usage and the implementation of the hash
function remain separate obligations.

### Shared cell references and index bits

[Prefixes.fromBytes](check/cells/Prefixes.lean) relates a successful
conversion to two ways of counting references. Both start with the
ordered root list. One visits the cell rows in wire order and the other
in reverse order. Repeated roots and repeated child references count
once per occurrence. Each counter stops at two.

For an input with cache bits and for the canonical output, each low
index bit is set exactly when the corresponding cell occurs more than
once. The proof recomputes the counts after normalization, which may
change the numbering and sharing of cells. Given a complete scan of the
declared body and legal references, [mismatch](check/cells/Prefixes.lean)
rules out both indexed and streaming acceptance if a cache bit disagrees
with the counter. This applies to the decoded table and body. It assumes
neither a particular checksum verdict nor a native error order.

### Frame sequences and optional metadata

[Prefixes.readOne](check/cells/Prefixes.lean) reads the generic header
and runs exact conversion on the declared span. On byte input,
[splitFrame](check/cells/Prefixes.lean) characterizes success by a
successful exact conversion of a prefix and returns the untouched suffix.

[batch](check/cells/Prefixes.lean) consumes any finite sequence of
accepted frames, either as received or after canonical re-encoding.
It preserves the ordered roots, canonical bytes and trailing input.
[partitioned](check/cells/Prefixes.lean) recovers a source partition
from a completed read. If the next frame is truncated, the caller
retains the completed results and the entire partial frame. This is a
caller checkpoint. A failed native read may advance its stream cursor.

For a single root, [flagAtEnd](check/cells/Prefixes.lean) locates the
optional byte immediately after either encoding. Missing and zero mean
false. A nonzero byte means true. The theorem describes framing only.
It does not validate a block descriptor or its proof chain.

## Boundaries of the first bag in a buffer

[Boundary](check/cells/Cells.lean) derives the end position from the
generic frame header and checks every addition against a 64-bit bound.
The declared index size fits for four-byte counts and offsets up to
eight bytes wide. The exact parser still checks the extracted frame.
The model distinguishes three callers.

* A stream consumes one declared frame, checks its own CRC and leaves
  the suffix available to the next read.
* A whole-buffer decoder accepts extra bytes when the first frame is
  complete. With CRC enabled it checks all bytes before the final four
  against those final four. The model reconstructs a local checksum
  after validation so the exact parser can reuse the unchanged cells.
* Strict storage requires exact length before checking the cells.

The proof for any accepted input and suffix gives the stream cursor,
the memory decision and the strict length decision. It also treats a
damaged first CRC followed by a new trailer. A checksum of the complete
buffer can agree while the stream rejects that first frame.

[Replay](check/cells/boundaries.py) compares 156 buffers in six modes.
They cover short headers and bodies, appended bytes, a second frame
and changed and renewed trailers. There are 90 memory acceptances,
108 stream acceptances and 18 strict acceptances. Of the 36 differences
between stream and memory, 27 accept only on the stream and nine only
in memory. The listed historical Rust adapters call the stream reader.
The C++ adapter and new codec pins must follow the memory decision.
The Rust reader probe runs the readers in sequence. It checks the
first failure, including strict length rejection after both earlier
readers succeed. It cannot attribute later reader decisions on rows
where an earlier reader already failed.

A separate replay binds the Rust preflight body at bb4349ba to 1,118
length combinations, including checked-add overflow. The test harness
supplies the five header fields the function reads and maps errors to
unit. Four changes to comparisons, CRC width and index selection must
change the expected number of decisions before restoration.
The boundary result assumes parsed widths and a stable source. It
excludes callback interruption, I/O errors and custom metadata budgets.

## R13 evidence inventory

The [target list](check/cells/paths.tsv) binds 30 review areas to
named Lean results and mandatory replay receipts. The CI controls
check each name, declaration audit and receipt against the live gates.
This inventory records evidence and its limits. It does not infer
production equivalence from the presence of a test.

The general mixed-frame model assumes bytes, exact consumption, the
specified widths and a common digest function. It leaves out permissive
trailing data, virtual cells, state-dependent compression, callback
interruptions and storage faults. Native coverage of mixed canonical bytes, decompression and
reader variants is finite. The LZ4 sequence proof assumes independent blocks.
Equivalence to all native I/O paths remains open.

## Stored root metadata

Cells.Stored extends the compact profile to a single level-zero root
at index zero with descriptor bit 4 set. A 32-byte digest and a two-byte
depth follow the descriptors. Lean proves removal after insertion for a
valid first record, recovery of the original records and exact reinsertion
for any successful removal. The length must still fit the one-byte size
field for a byte encoding. AnTT checks the Rattle flag update and its
inverse. Both drivers check the metadata against the observation table.

There are 26 valid roots (padded and aligned leaves, shared references
and a library) and 884 single-byte changes. Model round trips retain the
metadata. Native mode zero omits it and uses the unmarked descriptor
when calculating the root. The observer derives expected fields from
the unmarked graph. Missing, short, long and changed tables add 104
model refusals to the 16 above.

## Metadata on generic level-zero records

Cells.Marked pairs each record with either no metadata or 34 bytes.
The generic reader retains both the flag and bytes on every marked
record. Index offsets and CRC32C include them. Lean proves the inverse
for one record and a sequence, bounds the encoded bytes, and proves
a byte round trip under the width, metadata and observation premises.
A successful checked parse reconstructs the original encoding and
matches every marked entry to its own slot in the observation table.
The graph, roots and height are checked separately by the replay.
The compact reader falls through to this reader for a marked child.

The added graph references one child twice. For all four index widths,
eight size widths and four combinations of index and CRC, mark the root,
the child or both. These 384 valid cases have 2,048 changes to the first
or last digest byte or either depth byte, 192 wrong offsets and 192
corrupt checksums. Recompute CRC after changing a field or offset.
Another 1,536 model refusals check absent, short, long or altered tables.
The Rattle loop uses the proved tag and byte checks at each position.
Its indexing and the observer supplying the table still require review.
The observer assumes level-zero records.

## Cache flags on marked records

Cells.MarkedCache counts roots and edges by cell index. The byte offset
includes the stored fields even when only one record is marked. Lean
proves that the low bit records repeated use, that byte serialization
round trips when each doubled offset plus its flag fits, and that a
successful check reproduces the frame and matches the observations.
AnTT checks the full 64-bit index comparison in Rattle. The loop that
collects the reference counts is tested separately.

The shared-child graph adds 246 valid inputs. For cache frames, vary
both widths and toggle CRC32C. At widths (1, 1) also exercise all three
nonzero combinations of reserved bits, with and without caching.
The drivers restore the received flags before checking CRC32C. This
normalization is tested outside the Lean frame theorem. The negative
cases change 1,312 metadata fields, 420 cache bits, 228 offsets and
123 checksums. Each valid frame adds four observation refusals.

## Stored fields in legacy frames

Cells.MarkedLegacy inserts the implicit root at index zero for the
marked record scanner. The encoder counts stored fields in the body
size and cumulative offsets, omits the root list and applies CRC32C
only for acc3a728. Eight Lean theorems cover root insertion, scanning,
byte range and round trips, exact frame recovery and agreement with
the supplied observations. The byte round trip assumes fitting widths,
a five-bit high field and correct observations. A separate decision
map relates the Rattle metadata offset to the 34-byte slice in Lean
and proves this slice fits for every checked marked item. The Rattle
contract uses a 64-bit offset for a 32-bit index. The driver enforces
the table length and record bounds.

The new graph has two edges to one library cell. Mark the root, the
library or both across 32 width pairs and two legacy magics. All 192
valid frames use zero high bits and must reserialize to a plain generic
frame with two records and two edges. The 1,696 rejection cases change
1,024 stored fields, 192 index entries, 192 root counts, 96 checksums
and 192 library tags. For unknown tag 5, regenerate both the embedded
metadata and the observation table from the altered graph. Recompute
CRC32C except when testing the checksum itself. Each valid frame
also tests missing, short, long and altered observations.

## Canonical order for two ordinary parents

The additional profile uses generic mode zero and one-byte fields. Two
parents carry distinct one-byte labels A and B. Their one to four
ordered edges point to one or two distinct leaf records labelled C or D.
The root list names each parent once, optionally repeating the first
at the end. The labels distinguish the cells independently of their
references. Identical subtrees stored in separate physical records,
weights that trigger special handling and deeper graphs remain outside
this profile.

At f076bc6d, `crypto/vm/boc.cpp` lines 318–324 and 341–384 visit each
root before allocating the roots, and allocate children from the last
edge to the first. Lines 540, 578 and 590 reverse allocation on the wire. A second visit keeps
the original slot. Here the two parents appear in reverse first-visit
order. The last edge of the first root discovers the first leaf. When
a different leaf is reachable it precedes this first leaf on the wire.
An unreachable leaf disappears. The original root list and edge lists
keep their order and repetitions, with indices updated.

Cells.Order implements this two-layer rule. Its original nine theorems cover
lookup in each layer, discovery, dropping unused leaves, equality of
targets, root and child observations in order, and serialization given a
successful transformation and an input satisfying Wide.fits. The Rattle
driver scans edges in reverse and records each new child once. AnTT
checks the slot computation for both layers. The decision map proves
that looking up this slot retrieves the original record under the
layer membership condition. The traversal, domain guards and their
correspondence to native allocation are checked by replay.

Cells.Roots proves that relabelling reachable ordinary records preserves
the ordered depth and digest observations. Supply a map on indices and
a decreasing rank on each live edge. The destination must contain each
mapped record with the same payload, flags and ordered references mapped
through that function. Unreachable records need no destination. Sufficient
traversal fuel ensures both computations succeed. This is a mathematical
traversal bound per path. It does not bound total work on a shared DAG.

For every successful Order.canonical call, Order.wireRoots derives these
conditions from the actual reader and slot transformation. It proves
that the output fits the selected widths, reparses both byte strings
and obtains the same ordered list of root depths and digests, including
duplicates, for any deterministic digest function. This profile uses two
records per path. The Lean replay uses the identity function to expose
the full nested representations. Python separately checks native SHA-256
results. Neither the native digest implementation nor general graph
ordering is proved here.

Order.idempotent also proves that normalizing the output again
succeeds with identical bytes. The proof checks both possible leaf
counts, preservation of the first root's last edge and the repeated
root case. The rewritten links are fixed points of the next traversal.

Start with 30 nonempty edge lists per parent and four root orders.
The 3,600 inputs have 3,600 distinct outputs, of which 2,732 add
previously unseen encodings. Check all 6,332 distinct inputs for
ordinary byte round trips and for canonical encoding. A second replay
of every output must preserve it. The Python observer computes indices
by reversing the list of distinct allocations, compares root hashes
before and after rewriting and checks native reserialization digests.
Only the two models receive a leading 258 for the ordering operation.
Fifteen additional out-of-profile requests must fail that operation.
These include valid BOCs outside the two-layer domain.

## Equal contents in a depth-two graph

Selector 259 requests a separate normalization from the two models.
Use generic mode-zero BOCs with one-byte widths and one ordinary root R
whose two to four references visit every branch. One or two ordinary
branches labelled A or B each reference one or two ordinary leaves
labelled C or D. The input holds one or two leaf records. Repeated
labels and repeated references are allowed at both layers.

Read the root edges from right to left and allocate each distinct branch
once. Traverse the branches in allocation order and their child edges
from right to left to allocate distinct leaves. Emit each layer in
reverse allocation order. Rewrite references to the resulting slots,
preserving the original edge order and multiplicity. Discard unused leaves.
Native allocation uses hashes. The models compare structural content,
assuming distinct content has distinct native hashes on these inputs.

Lean proves the packed key preserves the label and ordered child content,
that retained records are unique and reachable, and that the rewritten
indices retrieve those records in order. For every successful
Sharing.canonical call, Sharing.wireRoot proves that the input and
output both reparse with the same level-zero depth and root digest.
The proof derives a map from physical records to their content slots.
It allows different indices to share a destination and imposes no
requirement on discarded leaves. This equality needs only determinism
of the supplied digest. The assumption about distinct hashes concerns
the comparison with native allocation.

Sharing.idempotent proves that normalizing again yields the same bytes.
The proof bounds the retained layers, derives wire validity, and shows
that the reader recovers the same ordered branch list from the output.
The AnTT contract and decision map check
the arithmetic key for binary labels and a three-way tail code representing
absence, C or D. Parsing, traversal correspondence and native hash behavior
are checked by replay.

Start with two branches and two leaves, using label pairs AB or AA and CD
or CC. Each branch has six edge lists. The root has 22 lists visiting
both branches. Of 3,168 inputs, 528 yield three records, 1,452 yield four
and 1,188 yield five. Include all 1,140 distinct outputs for a total of
4,011 distinct inputs. Check stable normalization and unchanged root hashes.
The models also reject 16 out-of-profile requests for this selector.

## Two chains crossing the weight threshold

Selector 260 normalizes one ordinary root R pointing to two disjoint
unary chains. Every payload is one byte. The first chain contains 2–95
A records and the second contains 2–32 B records. All records must be
reachable. Use one-byte indices and minimal size width in a generic
mode-zero BOC.

The root distributes 63 weight units. B always fits its share, leaving
at most 63 minus its length for A. Unary edges cap child weight at 63.
The upward pass sets a record's weight to zero if its final subtree
weight exceeds that limit. Such a record's descendants are allocated
early. This weight condition is independent of exotic cell flags.

Both heads come immediately after the root. For A length a and B length
b, the number of A descendants serialized before B's descendants is

* a minus one when a + b is below 64,
* zero when a + b reaches 64 but a alone is below 64, and
* a minus 64 when a reaches 64.

The AnTT contract checks this split. Lean connects it to unary weight
recalculation and the root budget. The graph proofs cover forward,
disjoint chain slots and lookup of both chains. Each unary record
occupies four bytes except its three-byte terminal. With a five-byte
root, the exact serialized body size is 3 + 4(a + b). The proof derives
Wide.fits for the generated records, including the transition from 255
to 259 bytes. It also proves that the reader recovers both lengths.

Given only successful normalization by Chains.canonical, idempotent
proves that normalizing the output again yields identical bytes.
wireRoot reparses both encodings and proves that both root computations
succeed with the same digest for any deterministic digest function.
The model uses descriptors, byte payloads,
two-byte child depths in order, then child digests in order. It assumes
the digest implementation and its correspondence to the native clients.
The native allocation procedure is checked by replay.

The Python observer simulates the downward limits, upward recalculation
and reverse allocation. Test all 94 A lengths against B lengths 2, 3,
8, 15, 31 and 32. For each pair, test both contiguous chain layouts
and the stable canonical result. The 1,692 inputs include both size
widths. The models separately reject 17 out-of-profile requests.

## Verification scope

For each of the 12,035 successful selector 258–260 requests, Lean also
normalizes the output again and checks the nested representations of
the input and output roots with the identity function. This keeps the
full structure visible on these bounded graphs. Native comparisons use
SHA-256 separately. The 48 profile refusals never enter this extra walk.

Compare 24,153 keyed
cases across Lean, Rattle and both native clients, including the original
compact examples. Lean and Rattle additionally reject 3,408 invalid
observation tables. Compare complete native results, ordered root hashes,
canonical flags and digests of the expected reserialization. For single
leaves expect minimal widths. For the two-leaf examples derive reversed
first-occurrence order and eliminate unreferenced leaves. This is a
fixture-specific canonicalization check. The independent representation
calculation uses descriptors, child depths and child hashes and trusts
the SHA-256 library. Depth 1,025 must be rejected by every participant.
Both frozen engines and the reviewed Rust main also run 5,040 frozen
codec fixtures, including typed TL-B data.

General canonical graph ordering, higher-level
masks, full exotic payload checks, resource proofs for the traversals
and native root computation remain open.

## Reading back the original bytes

[Cells.Inverse](check/cells/Cells.lean) relates the two Lean readers.
Given any byte list, a successful Wide.unpack recovers the original
field widths, proves Wide.fits and reconstructs the entire input with
Wide.pack. This follows from consuming each unsigned field, descriptor,
payload, reference list and record sequence with an exact remaining
suffix. The proof needs the byte bound because the reference readers
use natural numbers.

When byte 4 is a plain reference width of 1–4 and byte 5 an offset
width of 1–8 (zero-based), Wide.unpack agrees with Frame.parse in plain
mode, including on refusals. The result also applies directly to lists
of UInt8. A successful graph reindexing therefore supplies two exact
wire encodings and a valid translation between the records seen by the
frame reader. For the Frame and Cache readers at valid widths the
proof characterizes acceptance by field fit and exact encoding, with
the additional index bound for Cache.

These statements concern the record readers. They do not establish
graph validity, shortest-width encoding, validation of exotic payloads
or native parser behavior. Marked records and legacy formats remain
outside this result. The model replay compares both plain readers on
24,168 inputs from the layout pairs and checks byte reconstruction on
each success. For every width pair it also checks eight refusals for
truncation, trailing bytes, changed magic, cell and root counts, absent
count, body size and first descriptor. All 256 are model-only tests.

## Checking an ordinary graph reindexing

[Cells.Reindex](check/cells/Cells.lean) checks a pair of unindexed
generic bags. It needs no fixed graph shape or shared digest table.
It compares the records returned by Cells.Wide.unpack. A separate
structural check is still needed for native BOC validity, including
completion bits, resource limits and canonical header rules.

The checker pairs the root occurrences in order. It visits the source
table once in index order and adds pairs of child indices from the
candidate destination. These assignments are tentative. A second
pass checks every retained record against its destination, including
payload, partial-byte flag and the full list of translated references.
The final assignment must explain all root occurrences. Both tables
must be ordinary and have strictly forward, in-range edges.

Each retained source must be a root or have a retained parent. Since
indices increase along edges, tracing parents always reaches a root.
Conversely, every child of a retained record must be retained. Every
destination must occur in the image. Lean proves that the retained
sources are exactly the reachable records, that there are no dead
destinations and that the destination table cannot grow. Repeating
a source index always gives the same destination. Distinct sources
may coalesce if their translated records agree.

For every deterministic digest function the ordered root observations
are equal, with each side evaluated using its own table length as fuel.
Each mapped record preserves depth and digest. After dropping unreachable
rows a depth bound holds exactly when it holds on the reachable source
records. Two successful reindexings compose on all reachable observations.
The checker proves preservation for accepted pairs. It neither chooses
a canonical order nor requires every possible merge of equal content.

The inferred list contains at most the root count plus four entries
per source record of valid arity. Lookup and membership use lists, so
this bound on the number of entries does not imply linear runtime.
The [replay](check/cells/reindex.py) limits each bag to 1,024 bytes.
It checks the 12,035 normalization pairs already compared to the two
native clients, plus 32 model-only width combinations. Seventeen
model-only controls cover missing, repeated or conflicting root slots,
edge order and length, invalid references, dead destinations, changed
payloads, truncation, splitting a shared record, partial-byte flags and
an exotic record.

## Admission after reindexing

The [Lean oracle](check/cells/Oracle.lean) uses Graph.validGraph with
a depth limit of 1,024. It first checks record structure, then compares
both edge scans and the suffix reader. A disagreement raises an error
separate from graph refusal. Graph.read combines the plain frame reader
with the same root and graph checks for an empty observation table.

Given two byte lists accepted by Reindex.accepts, the target passes
Graph.read exactly when **each reachable source record** meets the
depth limit and has a valid completion bit. For an odd descriptor the
last payload byte must have at least one of its low seven bits set.
If the source passes, the target passes and both yield equal ordered
root observations for any deterministic digest function. If every
source record is reachable, admission is equivalent in both directions.
A discarded record can otherwise cause the source alone to fail.

The [model checks](check/cells/reindex.py) replay 620 pairs with at
most 8,192 bytes per bag. For all 256 final bytes they test a retained
partial byte and one dropped with an unreachable leaf. All 32 width
pairs cover limits zero and one, repeated roots and references, and a
discarded path. Six deep pairs use 1,023 through 1,025 edges with a
root at either end. Six more check empty tables or roots, out-of-range
roots and invalid edges. These inputs exercise the Lean readers only.
The theorem does not extend to marked, legacy or exotic records,
nonempty observation tables or native client acceptance.

## Ordinary payload length

[Cells.Payload](check/cells/Cells.lean) relates the length projections
of two readers to a single decoder. On ordinary unmarked records the
payload starts after the two descriptors. The second descriptor
`d2` encodes `(d2+1)/2` whole bytes, with integer division. An even
descriptor uses all their bits. For an odd descriptor the final byte
must have a nonzero low-seven-bit field. The least significant set bit
is the completion bit.

The Lean proofs cover every bounded byte list of the declared length.
They relate the reverse tag scan to the last-byte count even when
the C++ character is sign extended. They recover the original descriptor
and a length of at most 1,023 bits on success. They also characterize
both refusals for an odd descriptor, final byte 0x00 or 0x80. Every
record returned by Graph.read satisfies the two length projections.

[The excerpt replay](check/cells/payload.py) checks complete payloads
at f076bc6d and bb4349ba. The script verifies three source file digests
before compiling the selected lines from those commits.

* The C++ adapter includes the descriptor length assignments and
  `CellSerializationInfo::get_bits`. It uses a string view and optional
  result, ordinary offset 2 and a checked 32-bit trailing-zero count.
  The compiler runs with signed and unsigned char separately.
* The Rust adapter includes `cell_data_len`, `cell_data`, `bit_len`,
  `find_tag` and `calc_d2`. It evaluates all three overlong tests from
  direct, file and stream reads. It sets the data offset to 2 and uses
  a complete slice whose length is the wire length without references.
* The replay covers all 65,281 descriptor and final-byte classes,
  counting the empty payload once. For payloads longer than one byte
  it fills the preceding bytes with either zeros or ones. Every length
  and refusal in these 130,049 rows must match the executable Lean
  projections and an independent low-bit calculation. Three edits
  change the rejection mask, aligned multiplier or trailing-zero count.
  Each must first disagree at its expected row before clean restoration.

The Lean proof concerns arithmetic and list models. The extraction,
adapters, compiler and runtime are trusted. Finite native checks give
evidence about the excerpts. They do not prove a production parser,
offset computation, metadata handling, error text or truncation logic.
The excerpt replay uses the existing FEE_TOS and FEE_RTOS histories,
g++ with C++20 and rustc.

## Payload decisions in Rattle

After checking the available space the [Rattle reader](cells_replay/src/main.rt)
passes the second descriptor and last payload byte to
[payload_bits](cells/src/lib.rt). It supplies zero for an empty
payload. The verified function returns 1,024 on refusal. Lengths
from zero through 1,023 feed both the special-cell layout test and
descriptor emission. The [AnTT specification](cells/specs/Lib.antt)
uses successively larger powers of two to locate the completion bit.

The [decision proofs](check/bridge/Decisions.lean) connect that
expression to Cells.Payload.decode and both length projections.
For a record of valid size the refusal value coincides with a failed
completion check. For every record returned by Graph.read the accepted
bit length meets the descriptor preconditions and yields the exact
wire header. Under Reindex.Valid each reachable source record and its
destination have the same length decision, first descriptor and payload.
The child slots follow the checked translation. These results do not
establish that the Rattle driver chooses the right byte offset or
constructs a valid translation for every graph.

Round 13 compares the compiled decision on all 65,536 byte pairs with
the low-bit oracle, including the unused second argument at length
zero. The complete Lean and Rattle readers also check all final bytes
for descriptors 1, 254 and 255. Of those 768 frames four must fail.
These checks are separate from the pinned native excerpt replay.

## Complete frames after reindexing

[Cells.Frames](check/cells/Cells.lean) accepts a generic ordinary source
with the supplied legal widths and flags, and a proposed destination
order in plain form. It reads the source, checks the reindexing
certificate and writes a new frame with the same settings. Cumulative
offsets, cache bits and the optional CRC32C are computed again.

For byte inputs, successful conversion yields a frame that decodes to
the proposed records and roots. If the source also passes the ordinary
graph gate, the new frame passes at the same depth limit and preserves
the ordered root observations for every deterministic digest function.
Each output row has a distinct source witness of equal encoded cost.
At fixed widths every removed row saves at least two descriptor bytes
and one index slot when indexed. Frame lengths agree exactly when the
row counts agree. Cache entries fit exactly when twice the body length
fits the offset field. Narrowing cannot increase size and retains
readability when counts and offsets still fit.

[Replay](check/cells/frames.py) uses six changed pairs from the two-parent,
shared and chain families across all 32 width combinations and six
index, cache and checksum modes. Lean checks both the fixed-width output
and a one-byte encoding against independently assembled bytes. The
driver includes 25 refusals and four cache checks at body sizes 127 and
128 with a repeated root. Lean and Rattle round-trip the 2,304 input
and fixed-width output frames. For those same inputs each pinned native
codec must return the ordered roots, canonicality and reserialization
digest expected from the one-byte encoding.

The certificate checks a proposed order. It does not establish which
order or widths a native writer will choose for arbitrary graphs.
The native comparisons are finite and the transfer theorem excludes
legacy formats, stored metadata and exotic records.

## Choosing widths for an ordinary table

[Cells.Width](check/cells/Cells.lean) counts bytes by shifting right
eight bits per step. The result is the least number of bytes that
holds a nonnegative integer, including zero bytes for zero. For a
nonempty destination table, choose the width of the larger of the cell
and root counts. Add that many bytes per reference to the descriptor
and payload sum. Choose the width of that body length, doubled for
cache mode. These choices minimize both widths among all fitting frames
for the same records, roots and flags. Equality of frame lengths at the
minimum forces equality of both widths. After a successful certified
conversion, the nonempty destination at these widths still decodes,
cannot grow and preserves admitted ordered observations. The paired
frame replay now calls this selector on its actual destination tables.

The ascending power-of-256 scan agrees with shift counting for each
tested magnitude. At f076bc6d, crypto/vm/boc.cpp lines 388–412 use the
cell count alone. At bb4349ba, block/src/boc.rs lines 622–632 and
937–947 take the maximum. The width pairs agree exactly when the root
count fits the cell count's width. One cell and 256 repeated root
occurrences need two bytes for the root count even though one byte
holds the cell count. Revision 63fd32788 changes the scan to use the
maximum as well. The patched arithmetic is proved separately in Lean.

[Width replay](check/cells/width.py) compiles the pinned sizing functions
with counter and flag adapters. It compares reference width, adjusted
body size and offset width against Lean and independent bit lengths.
The 1,188 synthetic rows include 432 intentional differences between
the two pinned formulas. Four edits must fail at specific positions.
The probes include the boundaries of one to four count bytes and one
to seven offset bytes. They exercise arithmetic, including combinations
that need not arise from actual graphs. No bag of the indicated size
is allocated. The C++ comparison assumes positive counts and raw size,
no stored hashes, exact arithmetic, and a scaled body below 2^56 to
avoid a machine-word shift. The model's ordinary framing proofs still
cover eight-byte offsets. This check does not address native ordering,
root-count admission limits or handling of oversized inputs.

## Constructing a forward order by traversal

[Cells.Visit](check/cells/Cells.lean) takes a forward ordinary table,
a nonempty list of in-range roots and a Boolean zero-weight decision
for each row. It visits roots in list order. A preliminary traversal
descends through ordinary children and immediately visits zero-weight
children. A visit processes the children in reverse reference order
before a second reverse pass allocates them. Finally the algorithm
allocates the roots. Prepending first allocations produces wire order
directly. Each row's original child list and every root occurrence
are then translated to the corresponding wire slots.

The proof handles arbitrary finite tables. With one unit of recursion
fuel per source row, strict forward references leave enough fuel for
every reached child. A finished row has all its children allocated.
Each allocation keeps their slots later in the output than the parent.
The final order contains every reachable index exactly once and no dead
row. Repeated edges and roots retain their multiplicities. Equal rows
at distinct reachable indices stay distinct. The traversal constructs
a valid reindexing certificate, so encoding at the selected widths gives
a readable frame no larger than the original fitting encoding and
preserves admitted ordered observations for any deterministic digest.

[Replay](check/cells/visit.py) supplies six already imported seven-row
graphs and every zero-weight mask on each graph. The C++ and Rust
traversals and Lean must match on all 768 ordered root lists, row
identities and translated reference lists. Four source edits check
zero-weight dispatch, child remapping and root remapping. A separate
Lean control drops a dead row while preserving equal leaves.

These comparisons use synthetic weight decisions. Native import,
hash-based merging, weight distribution, interrupted traversal and
resource limits remain outside this proof. Each native fixture has
all rows reachable. Adapters supply the cell containers and successful
budget and cancellation checks. Lean uses lists and linear membership
checks here and makes no claim about native runtime complexity.

## Computing the traversal weights

[Cells.Weight](check/cells/Cells.lean) numbers rows in the reverse of
native import order, with children at larger indices. The first fold
seeds weights bottom up at one plus the child sum, saturated at 255.
The next fold limits children from parents down. At each row, small
edges consume their actual weight. The remaining edges divide the
unused part of 63 in reference order with a fixed denominator.
Each occurrence counts separately, even when two references point to
the same child. Repeated writes keep the smallest imposed limit.
Finally, a bottom-up fold replaces each weight by one plus the final
child sum if that fits the cap, or zero otherwise.

The quota proof covers all fanouts up to four. A row's child weights
sum to at most 63 after limiting. Later caps only decrease weights, and
every partial sum in the final pass, including the starting one, fits
in 64. Seeding needs at most 1,021 before saturation. The zero decisions
feed the traversal certificate, minimal-width encoder and ordered root
observation proof above. The executable model caches each row update.
Its three weight vectors agree with the functional folds by proof.

[Replay](check/cells/weight.py) constructs 384 ten-row graphs with
distinct payloads, repeated edges, shared rows and multiple roots.
The adapter reverses a depth-first postorder to provide the input
numbering. Native extracts compare seed, limited and final weights at
every index. The adapters supply preloaded child lists and successful
budget checks, use a vector for the Rust temporary child list and take
a snapshot between passes. Stored hash accounting is disabled. There
are 69 graphs with saturation, 329 with a zero final weight and three
with final weight 64. For every graph, each full native codec checks
the original and Lean-generated plain frame against the expected
ordered roots, canonicality and reserialization digest. The resulting
bytes differ from the input in 106 cases.

The proof starts with an imported table. It does not establish native
import order, content merging or implementation equality in general.
An arbitrary forward order need not be the one chosen by a client.

## Import order and structural merging

[Cells.Import](check/cells/Cells.lean) starts at the ordered roots of a
forward ordinary graph. It traverses child references from left to
right and records each reached source index once, after its children.
Prepending these entries gives reverse postorder and drops unreachable
rows. This pass produces a valid reindexing certificate.

A second pass assigns structural identities from children to parents.
Two rows have the same identity exactly when both flags, payload bytes
and ordered child identities match. The rightmost member of each class
in reverse postorder is its earliest completed member in import order.
Keeping these representatives and rewriting the slots produces another
valid certificate. No two resulting records are equal. An externally
supplied identity map yields the same classes if identity equality on
this table agrees with equality of rows labeled by child identities.
The structural proof requires no assumption about a particular digest.

For a nonempty list of in-range roots, these passes feed the weight
calculation, ordered traversal and width selection above. A fitting
source yields a readable output no larger than its own encoding. The
ordered observations of an admitted source are preserved for every
deterministic digest function.

[Cells.Early](check/cells/Cells.lean) models a lookup before descent.
On a hit the traversal skips the entire subtree. On a miss it imports
the children and then records the identity. For the same graph and root
conditions, the resulting reverse allocation order equals the compact
table order above. Any injective renaming of the compact slots preserves
the order and the sequence of hits under that renaming.

Each compact row is allocated once. Each invocation comes from a root
or an edge of an allocated row, including repeated edges. Thus a row
gets a hit exactly when the compact graph uses it more than once. The
weight traversal permutes all compact rows and maps all occurrences
to their new slots. The low bit of the corresponding cache index entry
therefore records exactly whether the original identity had a hit.
This concerns the mathematical entry. Its encoding requires a fitting
width as in the frame proofs above.

[Replay](check/cells/imports.py) compares 384 ten-row inputs with
an independent Python traversal. It compares the Lean order and
5,406 hits, then checks the complete cache index after reranking.
Compiled client excerpts receive the same exact structural tokens.
They must reproduce every root slot, token, cache flag and child slot in
allocation order. In all, 2,118 rows carry the flag. Four edits change
memo hit results, child order or stored references. Two more suppress
the cache flag, once per client. The adapters model ordinary loaded
cells, initially clear cache flags, successful reads, budgets and
counters. They omit virtual cells and import failures.

Full codecs separately check both input and output in six modes for
4,608 calls per engine. The cases include partial bytes, equal subgraphs
with distinct indices, repeated roots and dead rows. 240 graphs shrink
and 144 have an unreachable content class.

Native equality is checked on these examples. The general proof covers
the Lean traversal with structural identities. It does not verify native
hash implementations, the native code or resource limits. The executable
structural search scans later rows for each candidate and is intended
for small fixtures.

## Canonical bytes and repeated encoding

[Cells.Fixed](check/cells/Cells.lean) proves that an ordinary graph
and any target with a valid reindexing certificate have identical
compact tables and ordered root slots after import. This includes
discarding unreachable rows, changing physical indices and merging
equal content. The certificate must preserve the ordered roots, row
labels, payloads and child slots. Equal root digests alone do not
supply such a certificate.

The proof compares two ways to name reachable rows. A table without
duplicate rows has equal slots exactly when the two remapped records
are equal. Induction on the remaining forward rows shows that both
tables group the same occurrences. The early lookup traversals agree
even with different recursion budgets. Both number the same first
completions consecutively, so their slot numbers and stored rows agree.
Consequently, weight calculation, traversal, width selection and frame
encoding yield the same bytes for a fixed mode and checksum choice.

For a forward ordinary table with nonempty in-range roots and fitting
input widths, structurally reading the output at its selected widths and
encoding it again gives exactly the same bytes. Switching frame modes
and back gives those bytes too when both modes have fitting widths for
the source. The mode and widths are explicit parameters of the reader.
The proofs use the existing Lean admission and encoding models. They
do not imply that a client accepts every such frame or that identity
tokens were computed correctly.

The executable path materializes the import table and final weights.
Lean proves it agrees with the same encoder. For all 384 import graphs,
[the replay](check/cells/Import.lean) reads the original plain frame,
normalizes it, reads and encodes it again, then switches to an indexed
cache frame with CRC32C and back. Python independently reconstructs
the intermediate frame and compares every byte. The existing full
client comparisons include the plain and checksummed cache modes.

## Whole-frame readback after normalization

The structural reader in `Cells.Fixed` can read a normalized table whose
body falls short of the [whole-frame minimum](#minimum-cell-data-in-a-complete-frame).
For an ordinary forward graph with fitting widths and nonempty in-range
roots, `Cells.Predict.gate` decides this check after import and structural
deduplication, before weighting or emitting the result. Let N be the
remaining row count and R the root list length, including repetitions.
Let W be the byte width of max(N,R), P the payload byte count and E
the number of child references, including repeated edges. The output
meets the minimum exactly when

```
P + E * W >= (N - 1) * W
```

The two descriptor bytes per row cancel from both sides. Reordering
changes neither count nor body length. Given successful source graph
validation, `Cells.Predict.criterion` also gives the readback result.
A passing frame preserves the ordered root values and yields the same
bytes when encoded again. A failing frame is refused at the guard.
These results concern the ordinary model at its selected widths. The
root value function is a parameter.

`Cells.Dense` caches records, representatives and weights in arrays.
Its update law also covers out-of-range indices via the original
fallback function. Lean proves equality to `Fixed.replay` for all
input lists, widths and mode choices. The [readback driver](check/cells/Readback.lean)
checks the prediction, complete-frame decisions, structural bytes and
stable repetitions. The model and the pinned codecs are checked
separately against the [same fixtures](check/cells/readback.py).

Each of six modes exercises four inputs and their four outputs.

* A chain with 254 links, a second root carrying one byte and one
  unreachable three-byte payload has 257 rows. Removing the unreachable
  row leaves 256 rows at width two. The 1,021-byte body is one byte
  short. The codecs can accept the input while refusing the output.
* A second payload byte reaches 1,022 bytes and passes.
* Sharing the one-byte leaf as both a repeated root and a child gives
  1,023 bytes and passes. Root slot order must survive renumbering.
* Two equal leaves merge into one referenced twice.

The complete Lean and Rattle readers return the original bytes or
reject. Native codec replies bind ordered root hashes, root counts,
canonical flags and the digest of the re-encoded bytes. The reviewed
historical Rust builds listed in `check/cells/minimum.py` accept the
six short outputs under their older rule. This comparison does not
establish universal equivalence of the native codecs.

## Equality across different sharing patterns

[Cells.Forest](check/cells/Cells.lean) compares two ordinary graphs
without a supplied correspondence. It expands each ordered list of
roots into a list of labeled trees. Nodes retain the descriptor flags,
payload bytes and ordered children, including repeated occurrences.
Physical row numbers and sharing are discarded.

For forward ordinary graphs with nonempty, in-range root lists, equal
trees are equivalent to identical imported tables and ordered root
slots. Each reachable source row can be found by its tree in the other
graph's compact table. Two rows in that table cannot expand to the same
tree, because equality of child trees implies equality of child slots
by induction and the compact records are distinct. Looking up each
reachable source row therefore constructs a valid reindexing certificate
to that compact table. Equal ordered trees preserve root observations
for any deterministic digest function.

Fix a frame mode and checksum choice. If each source fits its own widths,
the trees are equal if and only if the canonical bytes are equal. The
converse recovers both selected widths from the header, reads the common
frame and recovers the tree list. This also applies to byte inputs read
successfully at their declared legal widths with the same graph conditions.
The argument uses exact payload and child equality throughout. It makes
no inference from digest equality.

[The replay](check/cells/forest.py) compares 96 pairs of five-row graphs.
A root points to rows 1, 1, 2 on one side and 1, 2, 2 on the other.
The two children have equal contents and refer to separate equal leaves.
Neither direction permits a direct assignment of source rows to target
rows, since a repeated source row would need two distinct targets.
Lean checks both refusals and the common three-row result. Changing
a leaf payload, its descriptor parity, the root arity or the first root
gives 384 unequal pairs. For each equal pair the full codecs check both
sides in six modes, 1,152 calls per engine, against independent expected
root lists and canonical serialization digests. Explicit tree expansion
can grow exponentially with shared depth. It is used here only for
small examples and proofs and is not a client algorithm.

## Storage and compressed reads

The normal Rust codec uses the stream reader. A separate [native
check](check/cells/readers.py) sends 1,170 distinct valid inputs to
two pinned adapters. These cases include ordinary bit strings, shared
references, different root orders, a repeated root, index and cache
tables, optional CRC, stored metadata, libraries, proofs and updates.
Each result must match the ordered root depths and hashes derived from
the plain records. Explicit observations are removed for that calculation.

The [Rust adapter](check/cells/reader.rs) uses bb4349ba. It calls
`stream_read`, `read`, `read_to_storage` and
`read_to_storage_from_reader` on the same input. The two storage calls
use separate temporary in-memory maps. Each must finish without an
interrupt, insert the declared number of distinct indices and call cleanup. The
seekable cursor must reach the end. The test checks root observations,
not a persistent database or later dereferences through a cell loader.

The [C++ adapter](check/cells/reader.cpp) uses f076bc6d. Each client
reads every input and produces BaselineLZ4 and ImprovedStructureLZ4
packets. Both clients decode all four packets for each input, for
9,360 decompressions. The two improved packets must also have identical
bytes. Baseline packets use different serialization flags. C++ selects
mode 2 and Rust selects all flags, so the check compares decoded roots
and permits different baseline bytes. These cases use the stateless
formats. They establish no general acceptance or rejection rule for
other compressed inputs, predecessor states or higher-level masks.
The two adapters are offline tools for this fixed valid corpus, outside
the Lean and Rattle codec proofs.

## Reproduction

In each reviewed Rust checkout build
`cargo build --locked --release -p rtos_executor --example codec_conformance`
with a separate CARGO_TARGET_DIR. Under CODEC_TOOLS create one directory
per Git tree containing the corresponding codec_conformance. Digests are
pinned in check/cells/tools.json. Build the two [reader
adapters](check/cells/build-readers.sh) with the frozen C++ and Rust
repositories available as FEE_TOS and FEE_RTOS. FEE_RTOS must contain
bb4349ba. Supply a fresh output directory outside the checkouts and
the offline Cargo dependencies. Review the emitted digests against
check/cells/readers.py before installing the output `readers` directory
under CODEC_TOOLS. Compiler options, paths and library versions can
affect binary hashes. LEANTOS retains the previously approved reader
binaries. The adapter sources are unchanged. Review new hashes from the
renamed build targets before replacing those binaries.

Export CODEC_TOOLS and the normal
[controlled variables](CI.md), then run

```sh
check/antt.sh cells
bazel build --define checked=off //cells //cells_replay
check/cells-negative.sh
python3 check/round13.py --main
```

### Incremental input

[Prefixes.incremental](check/cells/Prefixes.lean) retries the unread
suffix when a new chunk arrives. Only completed frames consume the
remaining frame budget. Empty chunks and splits inside a header or
checksum are allowed. [allCuts](check/cells/Prefixes.lean) proves that
every finite chunking of byte input returns the same results and suffix
as a single read over the concatenation.

[reversible](check/cells/Prefixes.lean) recovers an exact partition into
accepted frames and the unread suffix, including when the budget exceeds
the number of complete frames. [partialTail](check/cells/Prefixes.lean)
preserves a strict prefix of a known next frame. An arbitrary failed
read alone cannot distinguish damage from truncation. The results cover
generic frames and exclude the optional metadata byte. They assume a
fixed hash function and depth limit throughout the read.

### Optional fields on shared graphs

[StoredGraph.transform](check/cells/Prefixes.lean) starts from a byte
sequence accepted by the generic converter. Select any subset of cell
slots. In those slots the writer includes the computed hashes and depths.
It omits the optional fields elsewhere. The index and checksum can change.
Cache bits require an index, and the scaled payload size must fit the
retained offset width. Both traversal directions recover the same ordered
roots. Converting the new frame yields the original canonical output,
even when several parents share a child.

[StoredGraph.mismatch](check/cells/Prefixes.lean) isolates a different
case. A well-shaped replacement with a nonempty field that disagrees
with its computed value can pass frame parsing. Both semantic readers
and the converter reject it. These results assume a fixed hash function
and depth limit. They cover the Lean format model. The writer does not
select a wider offset when the edited payload exceeds its capacity.

### Selecting internal fields by weight

[Weighed.production](check/cells/Prefixes.lean) tracks an imported cell
through the writer's visitation order and reference renumbering. When
internal hashes are enabled, the destination slot carries hashes and
depths exactly when the final weight is zero. The comparison uses the
assigned cap and the final child weights. A flag attached to an input
position cannot simply be reused at that position after reordering.

[Weighed.internal](check/cells/Prefixes.lean) starts with a fitting
table and a successful semantic read. It recomputes the offset width
after adding fields, including the extra bit for cached indices when
enabled. The resulting width is between one and eight bytes. Both
traversals recover the ordered roots. Conversion gives the same
canonical encoding. Unlike the fixed-width edit above, this writer can
widen the offsets. Cache bits still require an index.

[Weighed.policySlot](check/cells/Prefixes.lean) relates the modeled flag
tests for the two writers. The C++ root-marking pass starts with false
flags and only sets an already marked root. The Rust constructor clears
the top-hash bit. The proof compares slot selection for five-bit modes.
It assumes the modeled import keys and reference ordering and does not
verify every native entry point or its resource limits.

### Checking the names of reachable cells

[Census.checked](check/cells/Prefixes.lean) checks an unordered list of
names against a valid forest and an evaluated table. Each name must occur
on a reachable row, no name may appear twice in the list, and the list
must be at least as long as the structurally compacted table. Equal
structures must have equal names. These conditions force exact coverage
and equality of the two partitions on this input.

[Census.positions](check/cells/Prefixes.lean) counts repeated positions
in any bounded list of indices, including roots and child references.
[Census.readback](check/cells/Prefixes.lean) uses the checked names to
write the same bytes as the structural writer. It requires a fitting
input, successful projection, evaluation and semantic read, and an index
when cache bits are enabled. Conversion recovers the ordered root values
and canonical encoding. The argument is local to the observed graph.
Relating native traversal and resource limits to this model remains a
separate obligation.

### Import order and physical slots

The importer appends a row after processing its children. The model
numbers the resulting table in reverse order. [Physical.ordered](check/cells/Prefixes.lean)
checks the observed insertion order and the number of rows after structural
compaction. For a valid table where equal structures have equal names, the
check is equivalent to seeing the retained names in reverse table order
without duplicates.

[Physical.position](check/cells/Prefixes.lean) locates a row by its name
in that sequence. Two rows share a slot exactly when their names agree.
[Physical.outgoing](check/cells/Prefixes.lean) and
[Physical.rootSlots](check/cells/Prefixes.lean) preserve the order and
multiplicity of child references and roots. Readback still needs the
width, evaluation, semantic read and mode conditions above. These
statements concern the observed insertion sequence before reordering.
They assume the native traversal supplies that sequence.

### Checking import and reordering in one trace

[Replay.exactTrace](check/cells/Prefixes.lean) checks a sequence of
lookups, insertions and root completions. A miss visits the children
in reference order before inserting the parent. A hit uses an existing
slot. The inductive walk and the executable checker agree. A successful
walk inserts consecutive slots and preserves repeated roots.

[Stages.balance](check/cells/Prefixes.lean) counts each slot's uses
across roots and child references. Its insertion accounts for the first
use. Further hits explain the cache bit. The same trace records the
weight limits, roots before reordering and final slot assignments.
[Stages.pipeline](check/cells/Prefixes.lean) recovers the permutation
from the assignments and verifies the rewritten table and root indices.

The pipeline theorem requires a valid plain graph, a nonempty list of
valid roots, stable names and successful order and trace checks. The
theorem does not establish that every native execution supplies such
a trace or that the native writer emits the modeled bytes.

### Generating a trace and checking the resulting bytes

[Generate.generated](check/cells/Prefixes.lean) constructs the import
and reordering events from a valid plain forest. The labels on the
retained rows must be distinct. No recorded event is an input to the
generator. The import portion contains two events per root position,
one per retained row and one per outgoing reference of those rows.
This count plus one suffices as fuel for the recursive interpreter.

[Output.write](check/cells/Prefixes.lean) takes the preordering root
positions and the assignment sequence from the trace. Assignment j
occupies output row n − 1 − j among n rows. References are rewritten
using those positions and the observed final weights select the stored
fields. [Generate.recordIff](check/cells/Prefixes.lean) relates the
generated record to two checks on a supplied record. The events must
describe the same traversal and reordering, and the bytes must match
the writer applied to that record.

[Generate.roundtrip](check/cells/Prefixes.lean) proves that the generated
bytes recover the ordered roots in either reading direction and convert
to the canonical encoding. This requires a fitting table, a successful
semantic read, distinct retained labels and an index when cache bits are
enabled. Native traversal, label production and byte emission still
require separate correspondence checks.

### Reading one frame before generating the trace

[Entry.next](check/cells/Prefixes.lean) obtains the length of the first
generic frame from its header. It inspects just that frame and returns
the untouched suffix. For byte inputs, Entry.accessible equates this
successful read with readOne yielding the same ordered values, canonical
bytes and suffix under both modeled header admission predicates.

[Entry.run](check/cells/Prefixes.lean) constructs the label table from
the parsed items. Entry.exact relates the generated record to the event
and byte checks after a successful first read, with distinct retained
labels and an index whenever cache bits are enabled. Entry.result
recovers these checks, the consumed length and ordered values in both
directions at suitable output widths from a successful run on bytes.

[Whole.result](check/cells/Prefixes.lean) compares a stream reader,
a memory reader limited to the declared first frame and a memory
reader given the entire input. Under the same successful first read,
label and mode assumptions, the first two agree on the frame, events
and output bytes. The stream retains the suffix. The whole-buffer
memory read fails exactly when the first header requests a CRC and
the checksum over the entire buffer fails. A suffix alone does not
imply failure. These statements concern the modeled readers. The hash
and general correspondence to native implementations remain assumptions.

### Reading and resuming a sequence of generic frames

[FramesRun.scan](check/cells/Prefixes.lean) requests a specified
number of frames. A successful decode on bytes is equivalent to a
decomposition into that many independently valid frames and the exact
unconsumed tail. Each frame contains the input bytes, parsed view,
event and phase lists, and generated output. The stream reader and the
memory reader limited to each declared extent reproduce the sequence
with any replacement tail. An unrestricted memory reader is outside
this statement because its CRC may cover the tail.

A scan can be split at any frame boundary. The first call retains
the remaining bytes and the second resumes on that suffix. Reading
the generated frames with the same count recovers the original
ordered values and canonical encodings while leaving the suffix
intact. Requesting even one frame
beyond a valid sequence ending in a strict prefix of the next valid
frame fails. This is an all-or-nothing model result. It specifies
neither native cursor positions after errors nor crash persistence.

[Octets.result](check/cells/Prefixes.lean) derives the output byte
range from successful decoding. It accounts for the descriptors,
stored fields, payloads, references, header, index and checksum.
Conversion of the concatenated output to UInt8 preserves every element.
Reading that output with any byte suffix returns the ordered values
and canonical encodings and leaves the suffix unchanged.

Each emitted frame is shorter than 2^41 bytes, so a sequence of n
frames occupies at most n times (2^41 minus one) bytes. This arithmetic
bound does not guarantee available memory. Octets.lastCut covers a
reader returning the completed frames and the unconsumed strict prefix
of the next output frame, even with extra read requests.

### Reading a window at a known frame boundary

[Windows.result](check/cells/Prefixes.lean) starts at the byte length
of the preceding emitted frames. The requested count is clipped at
the end of the buffer. For a frame followed by another frame, all
three readers return its ordered values exactly when the request
equals its length. For the final frame, any request at least that
long suffices. The model uses natural numbers for offsets and lengths.

For an individual window, the stream reader needs the whole frame
and ignores any suffix. Strict storage requires the actual window to
end at the frame boundary. The memory reader needs the whole frame
and, if CRC is enabled, a valid checksum over the actual window.
A larger requested count on the last frame therefore differs from
supplying more bytes. These statements assume a known frame start
and a successful exact decode. They exclude native I/O failures,
allocation limits and arithmetic overflow in a caller.

### Step and workspace budgets for decoded frames

`Cells.Charges.billed` decodes a requested number of generic frames,
then charges their schedules in order. For each frame with r root
indices and n cells, the 64-bit model charges 12r + 1040n bytes of
workspace plus n bytes when cache bits are enabled. Step charges
include checksum chunks, index processing, root searches and cell
work in reverse wire order. The `precise` theorem relates both final
balances to the frame totals, the consumed prefix and the untouched
suffix. A balance of zero is allowed.

This is accounting after successful decoding. It assumes natural
number arithmetic and a supplied hash function. It does not establish
a native peak memory bound, equivalence of early exits, or the charges
for malformed frames.

### History admission before the first graph lookup

For a decoded generic frame, `Cells.History.beginGraph` models a fresh
history parser with remaining step, byte and cell allowances. The
outer header costs one step plus one per root and four bytes per root.
At that point both declared sizes must fit. This check reserves no
space. The inner reader charges its own header again as part of
`Cells.Charges.costs`. The first graph stack allocation costs 32 bytes
for four eight-byte entries, followed by one traversal step.

The model stops there, immediately before the first table lookup. It
assumes a materialized first root within the depth limit, room for
four stack entries, a 64-bit build and no competing charges. The
`explain` theorem characterizes a refusal by its accepted prefix and
the first unaffordable event. Later events preserve the refusal and
the balance. For an already recorded single root, `reuseBounds`
assumes the successful lookup takes between one probe and the number
of distinct entries. It does not derive the table layout or model
insertion, graph expansion, multi-root extraction or malformed input.

### Shared graph traversal

`Cells.Traversal.walk` takes a list of node indices in processing
order. On a new label it records the label and visits the children
last reference first. On a repeated label it skips the children.
With valid indices and at most four references per node, the initial
number of pending indices plus four times the node count suffices,
even for a cyclic abstract graph. This does not admit cyclic wire
encodings. A visit records the index, whether the label was new,
the prior label count and the number of remaining indices.

For an initially duplicate-free, closed set of labels, assume that
nodes carrying the same label have identical reference lists.
The final labels form the least closed set containing the initial
labels and all requested roots. Permuting or repeating roots preserves
membership. The visitation order and the cost of table probes may
change. A list of pending roots models visit order across roots. Its
length is not the capacity of the native per-root stack. The model
does not derive native labels or prove a particular table layout.

### Checked 64-bit accounting

`Cells.Counters.addWord` accepts a wrapping sum only if it has not
wrapped below the old counter and is within the limit. Its result
agrees with natural addition checked against both the word size and
the limit. With a valid reservation, the remaining allowance excludes
both the reservation and the amount already spent.

For any finite list of step and workspace charges whose individual
amounts fit in 64 bits, `wordTrace` relates two running counters to
natural-number spending. With initially admitted counters,
`machineEquivalent` characterizes success by the residual balances
of `Cells.Charges.run`. The proof assumes fixed limits and serialized
charges. It does not prove the sizes passed by each native caller,
lock behavior or failure of external storage.

### Native history counter check

The native round 13 run with `CODEC_TOOLS` requires standalone Kani
on a 64-bit target. For each requested RTOS revision it checks the
digest of the error type and the complete `add` function extracted
from `rtos/src/history_read_budget.rs`. Identical extracts share
one verification run. A change to the selected source lines requires
review before the check will run.

The `admitted` harness compares the helper with an exact 128-bit sum
and the wrapping comparison used by `Cells.Counters.addWord`. It
also checks that a rejected request leaves the original value intact.
The `reservations` harness assumes prior usage and reserved bytes fit
together and checks the allowance left after subtracting both. The
test changes the limit comparison to reject equality, requires an
admission counterexample, restores the extract and verifies both
harnesses. The concrete budget error replaces the generic error
wrapper. The check observes acceptance and the updated counter only.

## Ordered graphs with pruned leaves

[PrunedChain](check/cells/PrunedChain.lean) starts with a pruned leaf
and permits zero or more ordinary parents. [SharedGraph](check/cells/SharedGraph.lean)
extends the construction to forward references, including repeated slots.
[GraphInverse](check/cells/GraphInverse.lean) checks the reverse direction
from accepted wire records. [GraphModes](check/cells/GraphModes.lean)
relates both traversal directions and the six supported combinations
of index, cache and checksum flags. Cache bits require an index.

The graph codec uses root zero, whole-byte ordinary payloads, pruned
leaves, one-byte references and two-byte offsets. It admits 1 to 255
rows without an extra observation table. Cached offsets require a body
of at most 32,767 bytes. The results assume fitting tables, valid depths
and externally supplied labels. They preserve the given ordering and
leave label generation and canonical mode 27 outside the model.

## From ordered source graphs to mode 27

[Canonical](check/cells/Canonical.lean) starts with a successful
`readMode` on byte-valued input in the ordered graph subset above.
The model reorders the graph, writes mode 27 and reads it back with
the same root observation. [Supplied](check/cells/Supplied.lean) bounds
the output by 17 + 285n bytes for n source rows. Output references
occupy one byte and offsets occupy one to three bytes. With the proved
frame parameters, `Boundary.isolate` rejects every strict prefix.

[Routes](check/cells/Routes.lean) maps references to output slots.
[ObservedOrder](check/cells/ObservedOrder.lean) checks the resulting
postorder table. [VisitOrder](check/cells/VisitOrder.lean) recovers
that order from accepted events. [EntryTrace](check/cells/EntryTrace.lean)
generates the visit and phase traces from the original bytes. The
`domain` theorem characterizes success of this last step. In addition
to a successful read, rows sharing a name must agree and retained names
must be distinct. Labels remain opaque inputs throughout. The results
are limited to the modeled reader, writer and event generator.

## Ordered forests and repeated writes

[Multiple](check/cells/Multiple.lean) reads a complete frame with a
nonempty ordered list of in-range roots. Repeated roots are allowed.
Reference widths range from one to four bytes and offsets from one to
eight. The index must fit its representation and support the cache flags.
[R13Readback](check/cells/R13Readback.lean) checks both traversal
directions on the result, including root order and observations.

[Idempotence](check/cells/Idempotence.lean) feeds each result into the
next pass. Rewriting in any finite sequence of traversal directions
preserves the canonical bytes and generated traces after a successful
first pass. [CanonicalOrder](check/cells/CanonicalOrder.lean) compares
two successful runs on byte-valued inputs with the same supplied label
function and depth limit. Output bytes agree exactly when the ordered
root forests agree, including reference order.

The general run requires equal rows for matching names and distinct
names among retained rows. [Retained](check/cells/Retained.lean)
requires only the latter after decoding. [R13Admission](check/cells/R13Admission.lean)
relates the strict reader to Prefixes.convert. Root observations must
all have level zero. Reading a first frame also accounts for the exact
unconsumed suffix. These results concern the modeled readers and writers.
They leave native label generation and resource limits outside the proof.

## Ordered forests and structural output

[Relabel](check/cells/Relabel.lean) preserves root order and repeated edges
under a checked correspondence. [R13Transfer](check/cells/R13Transfer.lean)
requires covered destination slots, legal roots and forward references.
[Placement](check/cells/Placement.lean) constructs a root-first witness
subject to its capacity checks.

[Structural](check/cells/Structural.lean) accepts the same inputs as
Multiple.decode. With fixed opaque labels and depth bound, two successful
decodes yield equal structural bytes exactly when the ordered forests
agree. Labels need not be unique. For event-producing execution,
[Domain](check/cells/Domain.lean) additionally requires localInput.
Reachable rows sharing a label must agree on the special flag, parity,
payload and ordered child labels.

[RootLimit](check/cells/RootLimit.lean) assumes a complete decoded first
frame with valid bytes. The Rust model caps the configured root count at
16,384. The C++ model checks root count before level. A whole-buffer CRC
can observe a suffix beyond the first frame consumed by a stream reader.

## Row replay and reference counts

[NativeOutput](check/cells/NativeOutput.lean) separates parsing one
structural output frame with an arbitrary suffix from admitting the
entire buffer. Header admission on both sides additionally requires
fewer than 2^31 rows, at most 16,384 roots and the modeled byte budget
for references, the auxiliary table and payloads.

[ReplayRows](check/cells/ReplayRows.lean),
[Interruption](check/cells/Interruption.lean) and
[Continuation](check/cells/Continuation.lean) track callbacks in reverse
row order. At a valid stop the logical cursor has consumed the frame.
Aborting clears the staged count and a full replay restores it. The model
does not track file offsets or prove database durability.

[Resident](check/cells/Resident.lean) and [Exact](check/cells/Exact.lean)
charge serialized bytes. Zero disables the cap. Otherwise the limit must
cover the peak. The output theorem also bounds the source to 16,384 roots
and requires at most 50,000,000 source rows or at most 536,870,912 bytes
for the three tables. These bounds do not measure process memory.
[Counter](check/cells/Counter.lean) counts repeated roots and edge slots.
Subtracting edge uses in reverse order leaves exactly the root multiplicity.

## Finite reference count tables

[VectorCount](check/cells/VectorCount.lean) models the parent counters
with an array of 32-bit unsigned entries, one per decoded row. The count
pass does not check payloads or require every row to be reachable.
For fewer than 2^32 root positions, `admission` characterizes success
of this pass in both directions. Every root must be in range. Every
edge must name a strictly later row in range. Each slot must receive
fewer than 2^32 increments from roots and edges combined. Duplicate
references and root positions each count separately.

The reverse pass visits rows in reverse order but retains the child
order within each row. After a decrement the entry is zero exactly
when no root or remaining edge needs the slot. After the full pass the
counters equal the root multiplicities. `onStructural` applies these
results to a successful structural output with the source bounds in
the preceding section and preserves the ordered root observations.

The input to the count pass is the decoded index list. The native
bounded file reader checks roots before incrementing and uses a
separate root cap. The model assumes allocation succeeds, both passes
see the same rows and execution is uninterrupted. It does not derive
the indices from native reads, model pointer lifetime or measure memory.

## Descriptor lengths and reference counts

[Descriptor](check/cells/Descriptor.lean) reads two bytes at the start of
each record and skips its entire advertised span, including any optional
table. It requires the final span to fit even when no further descriptor
will be read. For rows satisfying Layered.valid and a reference width
from one to four, every record occupies 2 to 282 bytes. The scanner
recovers the row sizes and retains any suffix. On a data section of
exact length the preflight accepts precisely the cumulative ends for
an indexed section, or the empty table otherwise. A proper prefix cannot
pass even with a replacement index table.

[Preflight](check/cells/Preflight.lean) decodes the reference indices
from these same bytes, then seeds the finite counters. For such encoded
rows and fewer than 2^32 supplied root positions, acceptance is equivalent
to the stated table condition, valid root and forward edge ranges, and
the counter bounds. Repeated roots and edges contribute separately.
The input is the data section, with any index cache bits already removed.
This does not check the outer header, root cap, checksums, stored metadata
contents, reachability, payload canonicality or memory allocation.

## Indexed body bytes

[IndexedBody](check/cells/IndexedBody.lean) consumes the index and data
section together. It decodes one fixed-width big-endian word per row.
With caching enabled the upper bits give the end offset and the low bit
must equal the test for more than one use. The finite counters from the
same body scan include root positions and every child slot.

For byte input whose suffix after the index is an encoding of valid
rows, the check succeeds exactly when the index bytes are canonical,
all entries fit the index width, the reference ranges hold and the
counters fit. Success returns the cumulative ends and every count.
Every proper prefix fails, including cuts within the index. This uses
the same reference width and root count assumptions as Preflight.
The caller supplies widths, row count, roots and cache mode. Header
admission, checksums, metadata contents and storage effects remain
outside this check. The theorem concerns functional results and does
not require a particular native order of checks.

## Complete indexed frames

[IndexedFrame](check/cells/IndexedFrame.lean) takes a single byte list.
It parses the generic header and ordered root table before reading the
indexed body. The input must have an index, zero reserved bits, zero
absent cells and no checksum. It must end at the advertised boundary.

For byte input, success with a given header is equivalent to the existence
of a matching frame of valid rows that meets both header predicates,
field and index widths, root and forward edge ranges and counter bounds.
The proof reconstructs the encoded rows from the successful scan. The
caller supplies neither row validity nor widths, roots, cache mode or
the split between index and data. The returned end offsets and counts
include every row. Root and child occurrences contribute separately.
No proper prefix or nonempty extension of a successful frame can pass
this exact-length reader.

This is a structural check. The reader intentionally restricts the
reserved bits to the encoder's zero value. The native readers also
accept some noncanonical headers and can stop before a following frame.
Payload semantics, checksums, stored metadata contents, reachability,
allocation and native error order remain separate.

## First indexed frame and remainder

[Consumed](check/cells/Consumed.lean) reads the first generic indexed
frame without a checksum. It ignores both reserved bits and accepts an
absent count from zero through the cell count. For this structural
comparison it clears the reserved bits and writes zero into the absent
count at the original width. It leaves all row descriptors unchanged.
This header rule does not create missing rows or admit absent cells.

On byte input, success is equivalent to a successful exact read of a
prefix of the normalized input. The total length of that prefix counts
bytes in the original input. The result retains the exact original
suffix, including any flags or counts in the next frame. The earlier
indexed frame theorem supplies the structural conditions, ends and
reference counts for the normalized prefix.

Appending bytes to a successful input extends only the remainder. If
two frames each pass on their own, any proper prefix of the second
remains unread after the first and cannot yet pass. Supplying the
missing suffix restores the second result. The caller retains the
last successful boundary. The model makes no claim about a stream's
physical cursor after a failed attempt, or allocation, payload
semantics and native error ordering.

## First frame without an index

[PlainFrame](check/cells/PlainFrame.lean) applies the same header
normalization to generic frames without an index or checksum. Cache
bits require an index. The reader uses the indexed reader's size and
root limits only after checking that both the index and cache flags
are clear. It bounds the descriptor and reference scans by the declared
data length and supplies an empty table.

For byte input, success with given fields and suffix is equivalent to a
normalized frame with those fields and suffix, valid rows, both header
predicates, field widths, reference bounds and finite counters. A
successful scan reconstructs the encoded rows and returns cumulative
ends and counts including roots and repeated edges. Neither a decoded
body nor the position of the next frame is required as input.

The combined reader accepts either this branch or the indexed branch.
They cannot both succeed on the same byte input. The first result
determines the consumed length and original remainder. Appending bytes
extends only that remainder. Proper prefixes of an accepted single
frame fail and two such frames can be joined in either format. These
are structural properties of byte lists. Payload semantics, allocation,
checksums and the physical position of a failed stream are outside
the model.

## Reachability from all declared roots

[Reachable](check/cells/Reachable.lean) joins the ordinary first-frame
reader to the existing index-based import walk. For accepted byte input,
`decoded` parses just the normalized frame prefix to recover its ordered
roots and forward edges. `observed` retains the suffix and characterizes
exactly-once visits in completion order. Repeated roots keep their original
positions in the root list and point to the same completion slot. For
reachable indices, equal slots are equivalent to equal wire indices.

For every prefix of the rows, `prefixIff` equates positive reference
counts throughout that prefix with reachability of every row in it.
Forward edges ensure each non-root with a positive count has an earlier
parent. One positive count in isolation is insufficient because the parent
could itself be unreachable. Partial coverage is an observation and does
not reject a frame. The reader's input restrictions still apply. The walk
distinguishes rows by wire index. Comparison to a traversal deduplicating
on external cell labels requires distinct labels for distinct rows. There
is no claim about label construction or a native serialization order.

## Numeric cell replay commands

Three modules model all eight functions of
[cells_replay](cells_replay/src/main.rt) on numeric inputs.

- [CellWords](check/cells/CellWords.lean) relates indexed word reads
  through eight bytes to `Wide.consume`, relates emission to `Wide.emit`
  and checks the little-endian four-byte result against `Frame.checksum`.
- [CellLayouts](check/cells/CellLayouts.lean) relates the three layout
  projections to `Order.canonical`, `Sharing.canonical` and
  `Chains.canonical`, including their optional refusal results. These
  projections share the existing unpacking and graph readers where used.
- [CellCommand](check/cells/CellCommand.lean) composes a parser that tracks
  emitted bytes with the numeric argument scanner. Each successful parser
  step on byte input leaves a suffix that reconstructs the original input
  when appended to the emitted prefix. In particular, with a four-byte
  suffix the emitted bytes give the same checksum as the input prefix.

`dispatchExact` compares the state-machine fold to a recursive scan for
all numeric token lists, using the existing checksum and layout functions.
Both sides use the same structural decoder. For ordinary byte arguments
and for observations following 257, `byteCommand` and `observedCommand`
give the original bytes exactly when the parser consumes and restores the
entire input. Otherwise the answer is the singleton 256. Modes 258–260
first require ordinary decoding, then attempt their own layout. Mode 261
at the start lists payload sizes and ignores the remaining tokens.
An invalid control sequence has no result.

The projection takes metadata as opaque input. It assumes the driver's
numeric widths and sufficient runtime resources when compared with the
executable. It does not verify host argument parsing, printing, compiler
translation, every machine bound or acceptance by a production node.
The layout and decoder projections are hand-modeled. These checks leave
the separate public decision catalog unchanged.

### Reading a mixed stream in chunks

[StreamCut](check/cells/StreamCut.lean) repeatedly applies the mixed
first-frame reader to byte lists. Each successful step consumes the
declared size, and the final suffix admits no further first frame.
For any finite partition, retaining that suffix and appending the next
chunk produces exactly the same ordered results and remaining bytes as
a single pass. A strict prefix of a valid next frame after a complete
stream stays buffered in full.

The caller retains bytes from the last successful boundary. The result
makes no assumption about the physical cursor after a failed read. The
reader uses the same ordinary generic frames without a checksum as
PlainFrame. It stops at an unrecognized suffix without classifying the
failure as permanent or requesting a specific number of additional bytes.

### Exact frame boundaries

[PacketList](check/cells/PacketList.lean) characterizes complete consumption
of a byte list by the mixed reader. A packet passes the structural test
when its normalized bytes satisfy the plain or indexed source predicate
for a whole frame. These predicates fix the encoding of the roots, rows
and any index and impose the reader's limits.

A stream has no residual bytes exactly when it is a concatenation of such
packets. This includes the empty stream. The packet list is unique.
Every fully consumed prefix of a complete stream ends at a packet
boundary, and every packet boundary gives such a prefix. For any input,
the extracted packets followed by the unread suffix reproduce the input
byte for byte, preserving even the original header fields changed by
normalization. This result concerns the physical split of a given byte
stream. It does not imply a unique encoding for a cell graph.

### Re-encoding complete packets and mixed streams

`check/cells/Reencode.lean` follows the exact cuts from PacketList. For a
legal physical packet, `parse` consumes it in full and calls Reachable.recover
to reconstruct the roots and all rows. Serializing those fields with
Layered.frame produces precisely Consumed.normalize of the input. This clears
the two reserved flag bits and the admitted absent count, retaining the
widths, index and cache modes, root order, multiplicities and physical slots.
Reparsing returns the same fields. Two legal packets have equal decoded
fields exactly when their normalized bytes agree.

For every byte stream, replacing all complete packets with those encodings
preserves the ordered reader reports, physical lengths and residual suffix.
The replacement is idempotent, including when the first frame is incomplete.
This covers the same ordinary generic frames without checksum as PacketList.
It leaves native writer mode selection, graph reordering, special cells,
opaque label computation and physical failure cursors outside the theorem.

## Integer conversion checks

The [four integer fields](check/cells/ByteConversion.antt) describe the
accumulator guard, the multiply-and-append step, division by 256 and
the low byte. The [conversion proofs](check/cells/ByteConversion.lean)
compose these steps and compare them with the indexed read and shift
loops in [CellWords](check/cells/CellWords.lean).

For byte lists and widths zero through eight, reading at an offset
returns a value exactly when enough bytes remain. The Lean model uses
`none` for a missing span. The executable expects the caller to supply
a valid span. Writing appends the low bytes of the u64 in big-endian
order and preserves the prior output. Reading the appended bytes gives
the input modulo 256 raised to the width, including when the requested
width truncates the value. Writing a successful read reproduces the
selected bytes.

The default Lean runner checks seven reports and changes each scalar
field separately to check rejection. With the private tools,
`python3 check/ci-lean.py --byte-antt` also compares each rendered
field with its original definition in AnTT. The scalar fields and loop
projections are external contracts. The correspondence from executable
source to the Lean loops relies on manual review. Machine index capacity
and successful allocation remain caller assumptions.

### Reading a packet with a checksum trailer

[CheckedFrame](check/cells/CheckedFrame.lean) accepts exactly a legal
PacketList frame with bit 6 raised and the corresponding four checksum bytes
appended, followed by any untouched suffix. The ordinary reader determines
the body cut after lowering that bit. The trailer is compared against the
original flagged bytes, including any admitted reserved bits or absent
count. No checksum bytes from a following packet are required.

Every strict prefix of a valid checked frame fails as a standalone input.
Extending a successful read preserves the decoded packet and appends the
extension to the remainder. Writing the result with Layered.frame in checksum
mode normalizes the header, recomputes the trailer and preserves the length,
decoded fields and unread bytes on the next read. These statements use the
existing Frame.checksum and ordinary generic frame restrictions. They leave
native writer order, resource overheads, physical failure positions and
special cells outside the proof.

### Shared paths after renumbering

[SharedView](check/cells/SharedView.lean) compares packets through their
ordered roots and child references. Its certificate checks the inferred
slot tables in both directions against the normalized row keys. One
direction alone can collapse two equal leaves into one shared leaf.
The two checks together imply that every in-range slot returns to its
original number after mapping there and back.

The view gives the content and child count at each root and path, or
no result if a step fails. It also records whether two successful paths
end at the same slot. Both observations survive renumbering. The keys
retain the level mask, special flag, payload and completion information.
Physical widths and stored tables are outside this comparison.

The result requires successful checks. It does not imply that inference
always succeeds or that a reader accepts either physical frame.

### Counted streams of checked frames

[CheckedStream](check/cells/CheckedStream.lean) reads a requested number
of consecutive checked frames. For byte input, success is equivalent to
a decomposition into exactly that many wrapped legal packets and the
untouched suffix. The packets may have different widths and index modes.
Requesting zero returns the entire input as the suffix.

A successful read can be split at any intermediate frame count. Appending
bytes after it leaves the decoded packets intact and extends the suffix.
Rewriting the consumed frames preserves the total byte length, packets
and unread bytes. Repeating the rewrite gives the same bytes.

If the request cannot be completed, the reader returns no batch and the
rewrite returns the original bytes. An external reader may have advanced
through some complete frames before stopping. The model makes no claim
about rollback of its cursor. The scope is the ordinary generic format
and trailer check described by CheckedFrame.

### Resuming partial checked streams

[ResumeStream](check/cells/ResumeStream.lean) returns the longest readable
prefix within a requested frame count. It retains every byte from the
first incomplete or rejected frame. The result gives the exact threshold
for successful counted reads up to the request.

A continuation carries the unused frame budget and the raw suffix.
Feeding any finite list of byte chunks, including empty ones, delivers
exactly the packets from a single scan in the same order. At each split
the new delivery appends to previous deliveries. It never consumes the
same input position twice. Equal packets at different positions still
count separately. An empty retry adds nothing. Once the budget is spent,
all subsequent bytes stay in the suffix.

The number delivered is at most the request. The bytes consumed equal
the length of the normalized packet sequence, with at least four trailer
bytes per delivered frame. The suffix can grow to the entire input.
These bounds do not limit time, retries, peak memory or storage. The
caller must retain the suffix. No native cursor rollback is assumed.

### Single packet handoff

[Handoff](check/cells/Handoff.lean) models a path with one pending
packet. An offer requires an empty slot. A receipt must match the
pending packet and empties the slot. A failed event stops the path.
Splitting a list of events preserves the result when the second part
starts with the state returned by the first part.

For packets read successfully from byte input, equality of the checked
writer output is equivalent to equality of the parsed packets. Original
headers can normalize to the same packet. Different layouts can still
give different packets even if they describe the same graph.

A list of valid offer and receipt pairs finishes with an empty slot
exactly when the two packets in every pair are equal. Consecutive
receipts fail, while a new offer can reuse a previous packet. The
model covers neither global deduplication nor transaction execution,
routing or durable storage.

### Buffer limits for checked frames

[StreamBuffer](check/cells/StreamBuffer.lean) bounds the unread bytes
while a counted read still needs more frames. Assume the chunks so far
form a prefix of consecutive legal checked frames, each at most C bytes
including its trailer. The unread bytes are empty or a strict prefix of
one such frame. For a positive cap C, at most C − 1 bytes remain.
A frame missing only its final byte attains this bound. A new chunk of
length L gives at most C − 1 + L bytes to inspect.

The caller keeps the unread bytes for a retry while the request is open.
Once the count is met, it takes back the entire suffix. Further input
extends that suffix without producing more packets for this request.
The delivered packets, retained bytes and returned bytes together
account for the original length.

Both conditions matter. Without the legal prefix assumption, even a
one-frame request can retain arbitrarily many bytes. Even with legal
frames of a single fixed length, one completed request can leave an
arbitrarily long suffix for the caller. These are length bounds on the
model. They do not bound runtime, memory allocation or output storage.

### Root table order and repeated references

`check/cells/RootScan.lean` relates the two read orders for a generic
root table. Given the same reference width, cell count and root count,
`Cells.RootScan.both` checks agreement on rejection or on the ordered
roots and remaining bytes. It maps wire index `i` to internal slot
`n - i - 1` and counts occurrences of one arbitrary cell up to two when
caching is enabled. Child references are counted later. The separate
`finish` theorem adds the minimum body length check.

The model starts after header validation and assumes the same byte list.
Failure carries no cursor or error description. These proofs cover the
Lean readers. Native allocation, later cell decoding and the connection
to each production loop remain separate obligations.

### Indexed cell boundaries

`check/cells/IndexPartition.lean` checks adjacent offsets against a list
of independently supplied cell widths. Given the initial position, cell
number, cache mode, reference list and final limit, the same index cannot
describe two different lists of widths. Splitting at any cell boundary
preserves the absolute position and cell number in the suffix. Both parts
use the original reference list for cache bits.

The `readers` theorem connects the arithmetic check to `bounded` and
`streaming` via the existing record validity and byte reconstruction
conditions. Arithmetic alone permits zero lengths. Decoding still requires
valid records. The proof concerns Lean readers and assumes natural number
offsets. It does not cover native machine arithmetic or allocation.

### Reading children from the completed suffix

`check/cells/ReferenceSuffix.lean` folds the rows in reverse order and
appends each constructed value to a single buffer. For wire reference
`j`, the slot is `total - 1 - j`. The reader checks both bounds before
subtraction and preserves the order and multiplicity of a row's children.

`build` relates the whole fold, including rejection, to `Layered.build`.
`replay` reconstructs the inputs to any successful row using just the
prefix available at that callback. The model shares the existing step
function and assumes unbounded lists and natural numbers. It leaves
native storage, allocation failure and object lifetimes open.
