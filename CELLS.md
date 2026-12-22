# Round 13 · Compact cell graph encoding

The [Lean codec](check/cells/Cells.lean) takes an ordered graph of
level-zero records with no cached hashes. The wire profile uses generic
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

Rattle checks the descriptor, forward index and available byte predicates
against AnTT. A Rust-dialect driver checks the envelope, reads each record,
derives bit lengths and calls the proved operations before emitting bytes.
The executable rejects missing completion bits and out-of-range links.
Three mutations change the exotic flag, permit self-reference or reject
exactly fitting input. The common model inputs cover ordinary cells from
0 to 1,023 bits, a library reference, shared children up to four links,
truncations, bad references, padding, magic and counts.

## Native scope

The same 49 inputs run through both clients. Successful rows require
byte equality with the original through the clients' canonical flags
(TOS test/conformance/ref/harness-codec.cpp and RTOS
executor/examples/codec_conformance.rs), the reserialized SHA-256 and
an independent level-zero representation hash over descriptors, child
depths and child hashes. SHA-256 is a trusted library operation. Three
additional native cases test chains of depths 1,023 through 1,025. The
first two must serialize identically and the last must be rejected.
Both frozen engines and the reviewed Rust main also run the 5,040 frozen
codec fixtures. That count includes typed TL-B data. It is not a count
of independently proved BOC round trips.

General multi-root ordering, alternate width, CRC and index modes,
higher-level masks, full exotic-cell validity and the implementation
of native root computation remain open. Tests outside the compact
profile do not extend the Lean theorem.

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
