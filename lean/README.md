# Four-cycle-free graphs one vertex below the plane order for odd q

## Lean 4 supplement

This archive contains the Lean proof files needed for the bound on
\(\operatorname{ex}(q^2+q,C_4)\) and its sharpness for odd prime powers.
A copy of the four-cycle is forbidden as a subgraph, so extra edges
between its vertices are allowed in a putative copy.

For every odd natural number \(q\ge 10^{100}\) the proof gives
\[
  \operatorname{ex}(q^2+q,C_4)+q \le \frac{q(q+1)^2}{2}.
\]
There is no prime-power hypothesis on this upper bound. For odd prime
powers the lower bound holds with no size threshold. Combining the
two gives equality for odd prime powers \(q\ge 10^{100}\). Powers,
division and subtraction in the endpoint declarations are operations on
natural numbers. In particular the numerator is even for odd \(q\).

## Reproduction

Use a POSIX shell, Git, Python 3.9 or later and a standard Lean installation
managed by elan with `lake` on the path. No third-party Python packages
are needed. Extract the ZIP and run the following in the directory
containing `lean-toolchain`. Initial dependency installation requires
network access unless the pinned packages and their artifacts are
already present. Allow disk space for Mathlib and its cache.

```sh
lake exe cache get
lake env python3 verify.py
```

If the binary cache is unavailable, use `lake build Mathlib` in place
of the first command. Keep the supplied lockfile. A successful verifier
run ends with

```text
PASS: 102 modules, 403 axiom reports, warnings treated as errors.
```

The default is a sequential build. On a machine with enough memory
`lake env python3 verify.py -j 3` runs up to three independent Lean
processes in parallel. The verifier checks the SHA-256 digests, dependency
commits and source closure. It builds every local module from source
in a new temporary directory using `-DwarningAsError=true` and removes
the temporary artifacts on exit. It restricts the module search path
to that directory and the pinned dependency builds. A pre-existing
project build is unnecessary.

For a quick file integrity check before installing dependencies, use
`sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS`
on macOS. The manifest covers every distributed file except itself.
Do not redirect verifier output over the reference transcript.

## Entry points

Start with [OddAudit.lean](src/OddAudit.lean). It imports
[OddExact.lean](src/OddExact.lean) and
[OddBoundedError.lean](src/OddBoundedError.lean), prints six declaration
types and checks the three numerical statements above against explicit types.
The table locates the main statements in the proof.

| Declaration | Source | Purpose |
|---|---|---|
| `Erdos614.sparse_two_iff` | [FourCycle.lean](src/FourCycle.lean) | Converts the local four-vertex condition to Mathlib's four-cycle-free predicate. |
| `Erdos614.Odd.Small.graph_upper` | [OddExactUpper.lean](src/OddExactUpper.lean) | Upper bound on each admissible graph. |
| `Erdos614.Odd.Small.odd_upper` | [OddExactUpper.lean](src/OddExactUpper.lean) | Upper bound for `SimpleGraph.extremalNumber`. |
| `Erdos614.Odd.odd_lower` | [OddExact.lean](src/OddExact.lean) | Affine construction for odd prime powers. |
| `Erdos614.Odd.odd_exact` | [OddExact.lean](src/OddExact.lean) | Exact value for sufficiently large odd prime powers. |
| `Erdos614.Odd.induced_exact` | [OddExact.lean](src/OddExact.lean) | Equivalent minimum edge count for the complementary four-vertex problem. |

The upper bound combines [the first profile](src/OddFirstProfile.lean),
[the density estimate](src/OddSmallDensity.lean) and
[the second profile](src/OddExactUpper.lean). The estimate at
\(q^2+q+1\) used in the argument is proved in
[OddPlaneBound.lean](src/OddPlaneBound.lean). The graph for the lower
bound is defined in [OddAffine.lean](src/OddAffine.lean) and counted in
[OddAffineCount.lean](src/OddAffineCount.lean).

Section 6.1 also gives a bound with additive error \(5.5\cdot 10^{18}\)
for odd \(q\ge10^{21}\). In [OddBoundedError.lean](src/OddBoundedError.lean),
`Erdos614.Odd.one_below` proves this estimate and
`Erdos614.Odd.induced_lower` proves its complementary formulation.
They form a separate branch of the audit.

## Reading the dependency tables

Both files are tab-separated with space-separated lists inside cells.
An empty list is represented by an empty cell.

* [imports.tsv](imports.tsv) contains every local module in topological
  order, with its direct imports, role, physical source line count
  (including comments and blank lines), byte count and number of
  `#print axioms` commands. The `import_all` field records imports
  using the `all` modifier. In particular it records the edge from
  `OddPlaneFinish` to `OddGraphIntegral`. The local depth is zero for
  a module with only external imports. Otherwise it is one plus the
  greatest depth of a local import.
* [targets.tsv](targets.tsv) locates the six entry points above and
  the two Section 6.1 statements. Each row lists the transitive axioms
  reported by Lean and the local compilation dependencies of the
  defining module in build order. Counts include the defining module
  and any local adapter it imports. The external imports column lists
  the Mathlib roots imported anywhere in that closure.
  The module lists can include files unused by a particular proof term.
  For example, `odd_lower` and `odd_exact` share a source file.

## Dependencies and audit scope

* `lean-toolchain` fixes Lean 4.36.0. `lake-manifest.json` pins Mathlib
  to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and records its eight
  transitive packages at exact Git revisions.
* The 100 project proof files include the 99 local proof sources rooted at
  `OddExact` and the separate `OddBoundedError` file, all unchanged.
  The only additional Lean
  files are `OddAudit.lean` and a local import adapter,
  [FormalConjecturesUtil.lean](src/FormalConjecturesUtil.lean).
  The latter is a compatibility name used by `Exchange.lean`. It
  re-exports only Mathlib and contributes no declarations or axioms.
  No checkout of formal-conjectures is needed.
* [build.log](build.log) records a clean compilation. The 397 reports
  requested in the proof sources and the six repeated endpoint checks
  each list only a subset of `propext`, `Classical.choice` and
  `Quot.sound`. The counts refer to explicit `#print axioms` commands.
  Additional lemmas used in the endpoint proofs contribute to their
  dependencies transitively. Compilation order can vary in parallel builds.
* The distribution contains source and verification records. Lean
  binaries, dependency source trees, compiled module files and caches
  are obtained separately.

## Example resource usage

On 30 December 2026 a clean build of all 102 local modules on arm64
macOS 27.4 used cached, pinned dependencies. The verifier ran with
`-j 4` and `LEAN_NUM_THREADS=2`. Another verification job overlapped
part of the run. The figures give a single observation, with no
dependency downloads or compilation of Mathlib.

| Measurement | Observed |
|---|---:|
| Wall time including Lake startup | 190.09 s |
| Wall time inside the verifier | 188.02 s |
| Maximum child RSS reported to Python | 5.42 GiB |
| Temporary Lean outputs just before deletion | 41.35 MiB |

Wall times used a monotonic clock. Python's
`resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss` reports a
per-process peak. Concurrent workers can share mapped files and also
use separate memory. The observation gives neither total concurrent
memory use nor a minimum RAM requirement. Output size is the sum of
file lengths at cleanup, so transient disk peaks are excluded.

Separately, `du -sk` measured about 7.26 GiB for the nine cached
package directories together, including 6.73 GiB under the Mathlib
build directory, and 3.02 GiB for the Lean toolchain. These are
allocated sizes for existing installations, including sources and
other cached build products. Fresh installations may differ.
