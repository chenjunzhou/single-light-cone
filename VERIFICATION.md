# Independent verification guide

This guide starts from a fresh extraction. Do not run commands that write into the archive: the root verifier checks a closed file inventory. Set `WORK` to a new sibling directory and keep all package checkouts, caches, logs and outputs there.

## Inspect the recorded checks

Read the [claim index](CLAIM_EVIDENCE_MAP.md) and the [report guide](results/full-lean-run-2026-12-14/README.md). The recorded scientific checks use the same inputs as RC2. The [PDF replay report](results/rc4-build.json) covers the RC4 manuscript.

## What a PASS means

- `Inventory PASS`: every payload file matches the included SHA-256 manifest and no unlisted file is present.
- `Tier I PASS`: the shipped Lean declarations were built and audited under the pinned toolchain/dependencies; it does not formalize the whole paper.
- `Tier II PASS`: encoded symbolic/exact calculations and finite examples were freshly recomputed and matched the stated reference.
- `Tier III PASS`: specified numerical calculations, quadratures or grids passed their stated tolerances. This is not a proof for all parameter values.
- `BUILD_REPLAY match`: a clean TeX build matched the bundled PDF in extracted text, page bounds and 144-dpi raster comparison. It is not a proof of the physics.

The formal, symbolic, numerical and analytic evidence has distinct coverage. A claim may have more than one evidence type; never infer a theorem solely from a sampled computation.

## Tier 0: verify the package

From the extracted archive root:

```sh
python3 -I -B verify.py --inventory-only
python3 -I -B certificates/v51/verify_v51.py
```

The v5.1 verifier uses the Python standard library. It checks exact rational controls and a finite set of exact/numeric radial cases; see [CLAIMS_V51.md](CLAIMS_V51.md) for the general analytic arguments and finite test boundary.

## Tiers I–III: full verifier

Requirements: Python 3.14.5, Git, elan and the pinned Lean toolchain `leanprover/lean4:v4.36.0-rc2`, plus the exact Python packages in [requirements.txt](requirements.txt). The Lean package manifest pins nine Git dependencies. Network access is needed to fetch those commits and, in the default mode, the matching Mathlib cache. A source-only Lean build is available but may require several GB and much longer. The local macOS and clean Linux arm64 container runs are described below. The Linux run is a local Docker replay, not an external audit or hosted CI run. See the [Lean setup instructions](certificates/lean/README.md) for the exact toolchain.

Example (run from the extracted archive root):

```sh
WORK="$(mktemp -d "$(dirname "$PWD")/slc-replay.XXXXXX")"
python3.14 -m venv "$WORK/venv"
"$WORK/venv/bin/pip" install -r requirements.txt
"$WORK/venv/bin/python" -I -B certificates/lean/prepare_packages.py --output "$WORK/lean-packages"
"$WORK/venv/bin/python" -I -B verify.py --lean-packages "$WORK/lean-packages" --output-dir "$WORK/results"
```

The result directory must not exist before running. Do not use Python `-O` or `-OO`. Check `$WORK/results/summary.json` and `RESULT_SHA256SUMS.txt`; preserve the full output and raw logs when reporting a replay. If installation, network access or cache retrieval fails, report the failed stage rather than treating missing results as a pass.

For separate optional figure diagnostics, `code/replay_goldstone.py` prints JSON to stdout by default and is read-only; it rejects output paths inside the frozen archive. For the manuscript replay, use the external work directory shown below.

## Reproduce the manuscript PDF

Requires pdfLaTeX and Poppler tools. The script performs three pdfLaTeX passes using the bundled `main.bbl` and writes output only to a new external directory:

```sh
WORK="$(mktemp -d "$(dirname "$PWD")/slc-tex.XXXXXX")"
python3 -I -B BUILD_REPLAY.py "$PWD" "$WORK/rebuild"
python3 -I -B code/check_navigation.py "$WORK/rebuild/build/main.aux"
```

This checks text, page bounds and rendered-page similarity, not mathematical validity. The navigation check compares the index with the printed headings and compiled labels, resolves local links and compares the submission files with the master sources. To regenerate the bibliography separately, follow [manuscript/README.md](manuscript/README.md).

## Full local replay (2026-12-14)

A full run of the top-level verifier completed on macOS arm64 after installing elan. Environment: elan 4.5.0; Lean `leanprover/lean4:v4.36.0-rc2` at commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`; Lake `5.0.0-src+b35cb10`; Python 3.14.5; NumPy 2.5.5; SciPy 1.18.1; SymPy 1.14.0; mpmath 1.3.0. The nine Git dependencies, including Mathlib, were checked out at the revisions in `certificates/lean/lake-manifest.json`.

The overall verifier returned `PASS_SCOPED_V53`: Tier I `PASS_SCOPED_TIER_I_KERNEL` for 56 declarations (54 theorems and 2 definitions), with zero `sorry`, zero custom axioms, and only `Classical.choice`, `Quot.sound`, and `propext` observed; Tier II returned `PASS_SCOPED_EXACT`; Tier III returned `PASS_SCOPED_NUMERIC`; the v5.1 and conditional-response checks also passed. This is a scoped check of the shipped declarations and encoded computations, not a formal proof of the whole manuscript or of its physical interpretation.

Portable results are in `results/full-lean-run-2026-12-14/`. Raw `lean_v5_audit.json` and `tier_i.log` were omitted because they contain local absolute paths. The included Tier III report flags 13 of 26 Binder point-estimate rows outside the point-estimate tolerance; these are diagnostics, not failures under the verifier policy. No raw Monte Carlo chains are included.

The following Linux replay refers to the preceding Figure 5 preview, not to this RC4 candidate. The current revision was checked by rebuilding the PDF, comparing all pages, and verifying the file inventory and submission sources.

A clean Linux arm64 container replay of the previous preview (the paper PDF inside has SHA-256 `77f7a2706042f2c127a0e38636febe289c6edfb6588353ce0b86be32f5f771e6`) returned `PASS_SCOPED_V53`: all 110 payload files passed inventory; Tier I covered 54 theorems and 2 definitions with zero `sorry` and zero custom axioms; Tier II exact, Tier III numerical, v5.1 and conditional-response checks passed. Environment: Python 3.14.5, NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0, mpmath 1.3.0; Lean 4.36.0-rc2 (commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`); Lake 5.0.0. Nine pinned dependencies were fetched over the network; the verifier used the matching Mathlib cache. The run was a local Docker `linux/arm64` container, not a GitHub Actions workflow. The Binder diagnostic reports 13 of 26 point-estimate rows outside the point-estimate tolerance; these are not failures under the declared verifier policy.

The full Lean replay was independently run on macOS arm64 and Linux arm64; neither is an external audit or human certification. The paper still contains analytic arguments and physical interpretations outside the formalized declarations; see `CERTIFICATES.md`, `CLAIMS_V51.md`, and `CLAIM_EVIDENCE_MAP.md`.
