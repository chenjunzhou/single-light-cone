# Figure data and regeneration

The ten PDF files under `manuscript/figures/` are the release copies. `data/figures/generated_manifest.json` records their digests, and `baseline_sha256.json` independently locks the five carried-over baseline files. `source_provenance.json` distinguishes original source digests from staged CSV/JSON digests; relative paths and original filenames there are provenance identifiers, not additional runtime inputs. `citation_provenance.json` links the accompanying bibliography metadata. The rendering scripts need only the payload and the listed dependencies.

| v5 plot | Inputs under `data/figures/` | Scope |
|---|---|---|
| `v5_goldstone_matching.pdf` | `goldstone_matching.json`, `goldstone_rate.csv` | A2 matching/threshold benchmarks and the leading contact rate kernel |
| `v5_nonlinear_crossover.pdf` | `nonlinear_crossover.csv` | Selected nonlinear flow trajectories, not a proof of the invariant-tube theorem |
| `v5_finite_record.pdf` | `finite_record_examples.csv` | Finite polynomial-moment witnesses, not a continuum reconstruction result |
| `v5_cut_thresholds.pdf` | `goldstone_slow_cut.csv`, `tt_cut.csv` | Linear-dispersion polar-phase self-energy and scalar–tensor cut samples, not operator-independent spectra |
| `v5_spectral_control.pdf` | `spectral_weak_limit.csv` | Weak-limit controls, not a proof of a pole in either interacting theory |

From the extracted root, use a separate, writable work directory `WORK` outside the tree:

```sh
PY="$WORK/venv/bin/python"
export MPLCONFIGDIR="$WORK/mplconfig"
uv run --no-project --python 3.12.10 --with 'numpy==2.5.5' --with 'scipy==1.18.1' --with 'matplotlib==3.11.2' python -I -B code/make_figures_v5.py --outdir "$WORK/v5-figures" --manifest "$WORK/v5-figures.json"
uv run --no-project --python 3.12.10 --with 'numpy==2.5.5' --with 'scipy==1.18.1' --with 'matplotlib==3.11.2' python -I -B code/make_baseline_figures.py --outdir "$WORK/baseline-figures"
"$PY" -I -B code/replay_goldstone.py > "$WORK/figure-data-replay.json"
```

Use `WORK` and its Python environment from the [full verifier setup](VERIFICATION.md). The two rendering commands also require `uv`. `replay_goldstone.py` is read-only by default (printing JSON to stdout without modifying `data/figures/replay_report.json`); it recomputes angular-rate quadratures and exact finite moments and checks selected stored threshold diagnostics, while Tier III separately re-integrates the TT cut. The stored `replay_report.*` files are frozen reference outputs. The figure generators write new PDFs; metadata and rendering environment can affect byte hashes. Verify the release hashes separately and do not replace the frozen manuscript figures with regenerated files.
