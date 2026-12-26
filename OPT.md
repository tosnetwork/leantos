# Translation validation for the quorum threshold

On Linux x86-64 use Clang and opt 21.1.8, rustc 1.94.1 with LLVM
21.1.8 and Python with z3-solver 4.15.3. The two source repositories
must contain the baseline and reviewed revisions in
[validate.py](check/opt/validate.py). Use a new output directory.

```sh
python3 check/opt/validate.py /tmp/quorum-opt --sources "$HOME"
```

For each revision pair the runner compiles the real C++ header with
the existing proof type shim, both with and without the portable flag.
It also compiles the real Rust module with stand-ins for unrelated error
types. Each entry takes one defined unsigned 64-bit integer. The manifest
saves the exact commands, versions, revisions and file digests. The
optimized module is derived from the saved pre-optimization module in
the same run. The raw frontend output is retained for inspection.

## What the solver checks

For every input, the [translator](check/opt/ir.py) requires the reachable
code on both sides of the LLVM O3 pipeline to consist of a finite sequence
of scalar operations ending in a return. For the wide C++ exception edge
it requires the overflow test to be false. No reachable call, load, store,
loop or unwind is modeled. An unsupported reachable instruction fails
validation. The two executions therefore have only their return value
as an observable effect in this model.

Unsigned integers are represented by mathematical integers. Each
operation must fit its width without wrapping, including unflagged
arithmetic and narrowing. The signed overflow flags require nonnegative
signed operands and result. Shift counts and divisors are checked
constants. The checker also enforces nonnegative extension flags and
the return range. The negated conjunction includes equivalence, the
[shared formula](check/bridge/threshold.expr) and the least sufficient
threshold. Only UNSAT passes. Each SMT-LIB file can be replayed with Z3.

The controls change rounding, narrow the promised result range, add an
unjustified signed flag or make the exception handler reachable. Each
must give a counterexample. Calls and signed division must fail parsing.
The restored modules must pass again.

## Remaining assumptions

The proof starts after inlining and scalar replacement of aggregates.
It trusts the frontend, those initial transformations, LLVM well-formedness,
the type shims, the fragment translator and Z3. It covers these particular
IR pairs and the threshold function only. The full node, other transforms,
instruction selection, linking, ABI behavior, release binaries and other
architectures require separate evidence.

## Checking inlining and scalar replacement

Use the same dependencies and a fresh output path for the extended run.

```sh
python3 check/opt/early.py /tmp/quorum-early --sources "$HOME"
```

This command runs the pilot above for both pinned revision pairs and
also checks the raw frontend output and the intermediate module after
inlining. It splits the initial pass pipeline and requires the resulting
scalar module to match the pilot input line by line, apart from the
checked module identifier. The raw and inlined file digests must match
the reviewed LLVM 21 outputs. A different toolchain build can require a
new review even when the arithmetic is unchanged.

The [early interpreter](check/opt/early.py) follows direct calls with
one defined 64-bit argument. Each invocation has private stack slots.
Only whole-slot, aligned scalar loads and stores are supported. Reads
must follow initialization within a live interval. No pointer escapes.
Control flow is forward only, recursion is rejected and the solver must
exclude the exception edge. The model assumes adequate stack space,
the supplied function definitions, valid LLVM metadata and ordinary
single-threaded execution. It trusts the frontend, type shims, both
interpreters and the solver.

For each chain, the solver checks the absence of unsigned wrap and
lossy narrowing and equality of all four return values with the shared
formula. The runner saves traces, replayable SMT queries and file hashes
in each revision directory. Rounding changes in either earlier stage
and a reachable exception must produce counterexamples. Invalid stack
access, a zero divisor, recursion and a reversed branch must be rejected.
The original modules must pass again. Python optimization mode disables
assertions and is rejected. This check covers the specified wrappers
only. It does not extend to linking or instruction selection.
