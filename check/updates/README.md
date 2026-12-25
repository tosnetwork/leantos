# State update reads in candidate validation

This check relates a small Lean model to 417 previously recorded invocations of the Rust validator. It also supports reconstruction of all inputs from public RTOS fixtures. The fixed corpus contains 25 accepted candidates and 48 rejections across 73 contexts. The native recordings were made with RTOS `cc1e5ef143ec13efb0d78a9541ba212706c79449`. The repository stores the candidate summaries and a single digest of the ordered receipts.

## Run

From the LEANTOS checkout, with Python 3.10+ and Lean 4.37.1 on the path, run

```sh
python3 -IB check/updates/run.py
```

The default check needs no network, compiler cache, RTOS checkout or database. It checks all 13 theorem signatures and their axiom reports in a temporary directory, executes Lean on each request, reconstructs the event rows, checks the recorded digest and rejects nine targeted changes. These include a provider acquisition on a skipped branch before stock events are hidden, changes to the phase and fallback flag, and the loss of repeated reads. The two final numeric columns are the number of cell loads and the number of fallbacks.

For independent reconstruction, supply an RTOS Git repository containing the recorded revision. The second command selects the fixture revision already used by this repository's native quorum check. The four fixture families have identical bytes at both pins. Only the fixture source changes.

```sh
python3 -IB check/updates/run.py --rtos "$RTOS"
python3 -IB check/updates/run.py --rtos "$RTOS" \
  --fixture-revision aff10f52f35306bf772e2b2f951c2d7116a9a74d
```

The reconstruction reads seven fixture files directly from the pinned Git objects. It selects 73 contexts from 245 public rows and compares every reconstructed summary byte. The accepted and rejected outcomes are checked against the public fixture effects. The 48 rejections consist of 12 file mismatches, 12 previous state mismatches and 24 new header mismatches. The families are mixed v17 cross-validation, native v17 nonempty candidates, native shard transitions and first-merge collations. The supplied BOCs are read from each context or its family's shared blobs. The 73 candidates and 72 supplied predecessor BOCs include five merges. Six early file failures supply no predecessor. Reversing the two parents of each merge must change the prior-root verdict. Eleven edits to the first frame test truncation, extension, an illegal reference, an incorrect index, a bad checksum, a cache bit, a mask, the update child hash and depth, and a stored hash and depth. The last six edits recompute the checksum. All eleven must fail at their specified checks.

The public replay needs no local receipts. Its target digest is `2294f02e7cad17027b5e70eca8478c48960ea2ca7c958a7380af877a4a6b897e`. A local recorder can supply the 417 rows alone via `--receipts FILE`. This checks every byte in addition to the aggregate digest. None of these commands starts a validator or regenerates the native observations. A matching digest checks consistency with the fixed recording. It cannot authenticate how that recording was obtained.

## Input and receipt formats

`candidates.txt` has one space-separated row per context in family and fixture order. It records the family and fixture ID, skip-signatures flag, parent count, four comparison bits (file hash, prior root, logical time, generation time), equal-root flag, distinct cut count, planned read count, counts of virtualized and pruned reads, SHA-256 of the first requested key, SHA-256 of the full ordered key sequence, and the committed new root. Each key is 32 bytes. Empty reads use the empty digest. Comparisons skipped after an early refusal use a neutral true bit. The plan describes the update even when validation exits early.

For each context, emit the applicable modes in table order. Every receipt is an ASCII line with single spaces and a final LF. In order the fields are family, fixture ID, phase name from `STAGES`, skip flag, parent count, distinct cuts, positive-depth requests, unknown keys, mode, fallback count, JSON-quoted event string, read count, digest of the keys actually requested, accepted state root or `-`, planned reads, virtualized reads, pruned reads and equal-root flag. Digests and roots use lowercase hex. F, L and R record factory acquisition, loader acquisition and each key request. The stock provider exposes no callback events. The fallback count came from the validator's log.

| Mode | Calls | Reads | Fallbacks | Recorded setup |
|---|---:|---:|---:|---|
| stock | 73 | 0 | 49 | Unmodified offline provider |
| factory | 73 | 0 | 49 | Factory unavailable |
| loader | 73 | 0 | 49 | Loader unavailable |
| miss | 73 | 20 | 35 | First read fails if attempted |
| live | 73 | 7,468 | 15 | Lookup in the supplied predecessor graphs |
| fabric | 48 | 7,468 | 0 | Same lookup with the production query method |
| disk | 4 | 15 | 0 | Production query with isolated dynamic storage |

The first five modes use `validate_candidate`. The final two use `try_validate` with task dispatch enabled, no signature bypass and no Simplex resolver. The disk mode selects accepted candidates with actual reads whose requested subtrees are all complete. Only the requested subtrees were persisted in test stores. State providers and validator-set selection used explicit fixture data. The fabric label refers to the query method called by the production wrapper. No live consensus session was exercised.

## Correspondence and limits

| Code at the recorded revision | Check and boundary |
|---|---|
| `rtos/src/block.rs` 80–85 and 123–129, `rtos/src/validator/validate_query.rs` 834–836 | The native entry checks the file hash first. The audit decodes even the file mismatch fixtures to reconstruct their planned reads. No reads are attributed to those rejected calls. |
| `block/src/cell/mod.rs` 132–165 and 2032–2103 | `frames.py` checks the fixed one-root BOC profile with level masks zero and one, stored hashes, depths, ref counts, indexed cache bits and CRC. It recomputes lower and upper hashes with the standard library. |
| `block/src/blocks.rs` 526–559 and 1355–1378, `block/src/shard.rs` 790–810 and 1159–1180 | The update is the third block reference. The parser checks its child commitments. It combines predecessor proofs in declared order with the split-state tag when needed. Only generation time and logical time are compared in the new header. |
| `block/src/merkle_update.rs` 657–686, 787–845 and 969–1028 | The plan visits each expanded ordinary key once and preserves every pruned edge in order. The same-root path uses no reads. All selected updates have zero requests at positive Merkle depth and zero unknown keys. The planner rejects nested wrappers in a skeleton. |
| `rtos/src/validator/validate_query.rs` 1325–1418, 7705 and 7843–7919 | `Gate.decideStage` models the four selected checks. `Gate.route` models provider selection, the same-root shortcut and first-read failure after successful update prechecks. Other construction and final-root checks are assumed successful on this domain. |
| `rtos/src/validator/offline.rs` 88–90 and 140–153, `rtos/src/validator/fabric.rs` 117–135 and 251–266 | The offline caller forwards the skip flag to the simulated branch. Production queries set that flag to false. The two methods share the validation core. |

`Gate.unknown` separates the arithmetic of the mask and the key comparison from the question of reachability. The selected key can escape the old-key test only when the number of set bits differs from the depth plus one. `Gate.composite` demonstrates the predicate for mask 3 at depth zero. This makes no claim that a complete, valid candidate can carry that example.

The R13 `layout` and `child_byte` contracts in `cells/src/lib.rt` and `Special.exactUpdate` in `check/cells/Cells.lean` cover the wrapper shape and child observations. The existing `cells_replay` driver limits input size and rejects levelled descriptors. This independent parser handles the levels in these fixtures. Source correspondence, graph decoding, key order, digest collection and the recorded native execution remain outside the Lean proof. No end-to-end equivalence, trusted network origin or completeness for arbitrary graphs is asserted.
