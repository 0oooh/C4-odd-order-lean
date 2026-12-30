# Four-cycle-free graphs one vertex below the plane order for odd q

[![Zenodo DOI 10.5281/zenodo.25792848](https://zenodo.org/badge/DOI/10.5281/zenodo.25792848.svg)](https://doi.org/10.5281/zenodo.25792848)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-384657)](lean/lean-toolchain)

**Seohyeon Chang** · [Preprint (PDF)](https://zenodo.org/records/25792848/files/Chang-C4-odd-order-v1.pdf) · [Lean sources](lean/src/) · [Reproduce](#verify-locally) · [Supplement (ZIP)](https://zenodo.org/records/25792848/files/C4-odd-supplement.zip?download=1)

How many edges can a graph on $q^2+q$ vertices have if it contains no four-cycle as a subgraph?
For every odd integer $q\ge 10^{100}$, the paper proves

$$
\operatorname{ex}(q^2+q,C_4)\le \frac{q(q+1)^2}{2}-q.
$$

**Equality holds for odd prime powers in this range.** The lower-bound construction works for every odd prime power, without a size threshold.

## Read the proof

Lean verifies the finite argument in Section 6. Sections 2–5 give a separate asymptotic proof. For [Erdős problem 614](https://www.erdosproblems.com/614), the exact result covers $k=2$ and $n=q^2+q$ for odd prime powers $q\ge 10^{100}$.

| Result | Lean declaration in `Erdos614.Odd` |
| --- | --- |
| Upper bound | [`Small.odd_upper`](lean/src/OddExactUpper.lean#L98) |
| Matching construction | [`odd_lower`](lean/src/OddExact.lean#L35) |
| Exact extremal number | [`odd_exact`](lean/src/OddExact.lean#L50) |
| Equivalent induced-degree minimum | [`induced_exact`](lean/src/OddExact.lean#L64) |

[OddAudit.lean](lean/src/OddAudit.lean) checks the statements. [targets.tsv](lean/targets.tsv) lists the dependencies and axioms for each result.

## Verify locally

Install Git, Python 3.9 or newer and [elan](https://github.com/leanprover/elan). With the repository cloned, run the following from its root. If you downloaded the Zenodo supplement instead, start in the extracted folder and skip the first line.

```sh
cd lean
lake exe cache get
lake env python3 verify.py
```

The first run needs network access for the pinned dependencies. The verifier checks the file hashes and dependency revisions, then compiles the local sources in a fresh directory. A successful run ends with

```text
PASS: 102 modules, 403 axiom reports, warnings treated as errors.
```

[Build transcript](lean/build.log) · [Module dependencies](lean/imports.tsv) · [Reproduction notes](lean/README.md)

## Citation

Seohyeon Chang (2026). *Four-cycle-free graphs one vertex below the plane order for odd q*. Preprint and Lean supplement, v1.0.0. Zenodo. [doi:10.5281/zenodo.25792848](https://doi.org/10.5281/zenodo.25792848).

The [lean/](lean/) directory reproduces the archived supplement byte for byte. The Zenodo deposit is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper describes the use of OpenAI Codex in developing the arguments, writing the Lean proofs and preparing the manuscript.
