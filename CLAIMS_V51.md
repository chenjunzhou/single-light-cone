# v5.1 claim-to-evidence matrix (NC / B1 / B2)

This addendum concerns the inherited v5.1 checks in the v5.9 companion archive. B2 tests the radial response with externally prescribed phases, not a source-free static phase solution. For the full procedure see [README.md](README.md). Run the subset from the archive root:

```sh
python -I -B certificates/v51/verify_v51.py
```

The verifier accepts no arguments, uses only the Python standard library, emits one JSON object on stdout, exits nonzero with a JSON `FAIL` object on any failed precondition/check, and writes no files. It does not import the root verifier. `-I -B` avoids user-site imports and bytecode writes; no `-O`/`-OO` is accepted. The documented invocation is the required one.

## Claim → assumptions → evidence → boundary

| ID | Claim and conditions | Executable evidence in `verify_v51.py` | What is not established |
|---|---|---|---|
| NC | Minimal/free source record is a negative control: for squared speeds `q=(1,4,9)`, signed mixture `w=(5/8,-1,3/8)` matches normalization and first `q` moment while the response `sum(w/sqrt(q))` is `1/4`. | `negative_control_NC`: exact `Fraction` checks of normalization and first moment; response checked against `1/4`. | Not a universal theorem about every source record or preparation. |
| B1-A | Equal speeds with common `xi=1/6`: for compact coherent free-scalar preparations strictly inside a ball, the improvement term repairs the previous same-speed compact-profile mismatch for the specified ball functional. | `B1_curvature_completion.equal_speed_control` records the checked scope. This certificate checks the algebraic moment examples, not arbitrary field functions or modular-theory derivation. | No arbitrary states at the cut, interacting algebra, or full dynamical gravity result. |
| B1-B | Unequal speeds with common `xi=1/6`: the three-node pair matches the modeled instantaneous source rows `1, xi, q xi`, while the inverse-speed modular-response moment differs by `1/4`. | Exact rational checks of all three rows and response gap. | A controlled free/preparation-family result only; no arbitrary-state or interacting modular flow theorem. |
| B1-C | Speed-adapted `xi_a=1/(6 c_a)` changes the source protocol: for the same pair the exact residual rows are `0, 1/24, -1/24`; the source matrix has full rank. | Exact rational residual rows and exact nonzero determinant. | Neither completion is selected by the flat-space theory; one recovered response moment is not state tomography. No entropy in dynamical gravity. |
| B1-D | Finite source jets with common coefficient can leave an inverse-speed response gap for each chosen finite order `m`, if the species number is allowed to grow with `m`. | Exact barycentric moment cancellation and nonzero inverse-speed response for each separate tested `m=0..8`; reports corresponding tested `N`. | The manuscript's analytic argument covers arbitrary finite `m` with `N >= floor(m/2)+3`; code tests only the listed finite cases. It does **not** certify one fixed finite `N` against all jet orders. |
| B2-A | For the symmetric static radial Hessian `H=aI+b11^T`, distinct positive squared speeds and its positivity conditions, the cofactor identity gives an exact all-`t` resolvent response identity with first unmatched moment. | Exact `Fraction` cofactor-polynomial identity, exact Gaussian-elimination rank check of the cofactor coefficient matrix, direct rational matrix-inverse check at `t=1/7`, and sign checks, for `N=2..7` and three `b` choices each (18 cases). | The arbitrary finite-`N` statement is the manuscript's analytic derivation, not exhaustive computation: direct cases only `N=2..7`. It is not arbitrary full-QFT state reconstruction. |
| B2-B | The integrated quartic classical energy coefficient has fixed sign for the barycentric matched pair on the selected profile family. | 12 independent stdlib Gauss-Legendre Fourier integrals for `N=3,4,6`, `L=0.5,1,2,5`; the computed values agree with the archived rows within the declared tolerance and signs match. | The archived profile `g=r^2 exp(-r^2)` is Schwartz, not compactly supported. Its finite quadratures do not replace the analytic compact-profile sign argument. No experimental error/noise bound; scale inversion may be ill-conditioned. |

## Evidence provenance and execution policy

The v5.1 independent source files are bundled read-only under `data/v51_source/`. Before replay, the verifier checks SHA-256 for `verify.py`, `results.json`, and `boundary_map.tex` against pinned expected digests. The archived `results.json` is treated as expected data, never as fresh computation; the verifier independently recomputes the numerical rows and compares them with that reference. B1 arithmetic and B2 exact/numeric checks are executed by this verifier.

The bundled `data/v51_source/boundary_map.tex` is read only to confirm the named claim boundaries/positioning. It is not treated as proof. Its warning is followed: the gate-1/2 Goldstone results, exact pole assertions, the one-loop matching novelty claim, and dynamical generalized entropy are not promoted here.

Failures are explicit and closed: digest/input/context mismatch, malformed invocation, failed exact identity, failed numerical tolerance, unexpected count, or missing file yields a JSON `FAIL` and nonzero exit. No check silently degrades to PASS. The verifier itself performs no filesystem writes; no package-root file or existing v5 artifact is modified.

## Source references

- `data/v51_source/verify.py` and `data/v51_source/results.json`: original independent replay implementation and frozen expected rows; their integrity hashes are checked by the scoped verifier.
- `data/v51_source/boundary_map.tex`: positioning and explicit claim-boundary guidance; not independent proof.
- `manuscript/main.tex` (labels `eq:record-adm` through `eq:record-tree-gap`) provides the preceding source-record and tree-level context, and `manuscript/curvature_response.tex` (included by `main.tex`; labels `sec:v51-boundary`, `tab:v51-NC-B1-B2`, `prop:curvature-completions`, `thm:static-radial`, and `eq:v51-curvature-action`–`eq:v51-scale-expansion`) presents the consolidated NC/B1/B2 statements in the release manuscript. Their independent replay implementation and frozen inputs remain segregated under `certificates/v51/` and `data/v51_source/`.
