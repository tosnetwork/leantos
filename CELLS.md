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
that division and remainder recover its two arguments. Four mutations
change the exotic flag, allow self-reference, reject an exact fit or
change the accumulator radix. Driver traversal, encoding and depth
checks are tested. The harness takes at most 65,535 input bytes.
The Lean oracle checks depths from children to parents. The Rattle
driver propagates the longest depth from parents to children. Both
check forward links, root indices, completion bits, nonempty tables
and a maximum depth of 1,024. Forward links alone do not imply that
every record is reachable. The model preserves the supplied widths
and order even when clients would normalize them.

## Native scope

The 49 compact examples include ordinary records up to 1,023 bits, a
library reference, shared children, malformed links and truncations.
The 72 extra examples cover all 32 width pairs, root order and repetition,
deep chains (255, 256, 1,023, 1,024 and 1,025), bad indices, an oversized
body length and truncated wide headers and records. Compare 121 keyed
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

General canonical graph ordering, indexed and CRC envelopes, higher-level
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
