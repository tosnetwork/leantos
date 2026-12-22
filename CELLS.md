# Round 13 · Variable-width cell graph encoding

The [Lean codec](check/cells/Cells.lean) takes an ordered graph of
level-zero records with no cached hashes. The original compact profile uses generic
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
that division and remainder recover its two arguments. Five mutations
change the exotic flag, allow self-reference, reject an exact fit or
change the accumulator radix or accept a later index offset. Driver traversal, encoding and depth
checks are tested. The harness takes at most 65,535 input bytes.
The Lean oracle checks depths from children to parents. The Rattle
driver propagates the longest depth from parents to children. Both
check forward links, root indices, completion bits, nonempty tables
and a maximum depth of 1,024. Forward links alone do not imply that
every record is reachable. The model preserves the supplied widths
and order even when clients would normalize them.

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

## Native scope

The 49 compact examples include ordinary records up to 1,023 bits, a
library reference, shared children, malformed links and truncations.
The 72 extra examples cover all 32 width pairs, root order and repetition,
deep chains (255, 256, 1,023, 1,024 and 1,025), bad indices, an oversized
body length and truncated wide headers and records. A further 139 examples include
all four framing modes at every width pair with a nonzero child link,
eight altered CRC bytes and two wrong offsets plus a wrapped body size. In these cases request
the same framing flags for native reserialization. Compare 260 keyed
cases across Lean, Rattle and both native clients, including the original
compact examples. Compare complete native results, ordered root hashes,
canonical flags and digests of the expected reserialization. For single
leaves expect minimal widths. For the two-leaf examples derive reversed
first-occurrence order and eliminate unreferenced leaves. This is a
fixture-specific canonicalization check. The independent representation
calculation uses descriptors, child depths and child hashes and trusts
the SHA-256 library. Depth 1,025 must be rejected by every participant.
Both frozen engines and the reviewed Rust main also run 5,040 frozen
codec fixtures, including typed TL-B data.

General canonical graph ordering, cache bits, legacy header forms, higher-level
masks, full exotic payload checks, resource proofs for the traversals
and native root computation remain open.

## Reproduction

In each reviewed Rust checkout build
`cargo build --locked --release -p rtos_executor --example codec_conformance`
with a separate CARGO_TARGET_DIR. Under CODEC_TOOLS create one directory
per Git tree containing the corresponding codec_conformance. Digests are
pinned in check/cells/tools.json. Export CODEC_TOOLS and the normal
[controlled variables](CI.md), then run

```sh
check/antt.sh cells
bazel build --define checked=off //cells //cells_replay
check/cells-negative.sh
python3 check/round13.py --main
```
