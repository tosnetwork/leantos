# Independent recheck of the quorum driver

Use a trusted Linux x86-64 build host with the dependencies in
[README](README.md#reproduce), including the build of the pinned
tosnetwork/rattle checkout. Choose a new evidence directory. Run both
commands from the same checkout with the same Bazel output directory.

```sh
JOBS=6 check/backend/recheck.sh /datax/quorum-recheck
JOBS=6 check/backend/negative.sh /datax/quorum-recheck
```

The first command archives the pinned fork, builds AnTT and antt-core
from its locked Cargo workspace, then builds the quorum library and
driver. It compares the Bazel executable to its verdict and records the
source files, spec, proof caches, tools and verdict in inputs and tools.
The archived fork loads [the driver claim](check/backend/driver.antt).
Its independent rechecker checks the source claim, quoted MIR, backend
proof and program proof with both kernels. It requires the source and
cache listings to agree and checks the axiom dependencies of the claim
and final theorem. Its assembler emits **rechecked** from that MIR.
The wrapper checks for stubs and input drift, runs the pinned Lean and
native comparison, and tests 648 decimal inputs on both executables.
See receipt.json for distinct artifact identities and the output digest.

The second command changes the claim in a separate directory to demand
panic freedom. Only a type mismatch at Final.theorem counts as rejection.
The proof is unchanged. This checks whether the theorem proves a stronger
claim. It does not show that the program actually panics. The independent
receipt checks for altered bytes are integrity tests only.

## Scope and trust

* The [threshold proof](BRIDGE.md) covers the pure computation. The
  driver's default claim allows arbitrary I/O, panic and detachment and
  gives no totality guarantee. Parsing, formatting, termination and the
  observed exit status of the CLI are tested. The backend result attaches
  to the reassembled executable. The Bazel executable has a separate
  compiler verdict and may have a different layout and digest.
* Trust the pinned fork's source and type generation, the meaning of
  its contracts and library models, the AnTT build toolchain, the check
  scripts, the theorem statement, and the assembler assumptions in the
  [fork's recheck guide](https://github.com/tosnetwork/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/recheck/README.md).
  Both kernels run with native natural number, character and string
  operations. The proved kernel's theorem leaves sealing outside scope.
* The model assumes the specified Linux loader, process environment,
  memory limits, system calls and x86-64 instruction semantics. It does
  not certify hardware, firmware, kernel, host isolation, or any live
  deployment. The host, Bazel cache and build inputs must be trusted.
  Use an isolated build environment for untrusted inputs.
