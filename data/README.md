# Data and generated figure material

- `data/binder_estimates.csv`, `tier_i_lean_reference.json`, `tier_ii_exact_reference.json` and `tier_iii_numeric_reference.json` are inputs or frozen references for the verifier. `input_provenance.json` records their origin.
- `data/figures/` holds numerical tables, generated plotting inputs, hashes and provenance records for the paper figures. These are calculated results, not observational data. Start with [FIGURES.md](../FIGURES.md) for the figure-by-figure input map and regeneration commands.
- `data/nonlean_v5_inputs/` and `data/source/` contain frozen supporting inputs and an audit record.
- `data/v51_source/` is a frozen legacy subdirectory for the inherited v5.1 exact/radial checks, with its own `SHA256SUMS.txt`. `data/v51_source/verify.py` is an earlier implementation kept for provenance. The current entry point is `certificates/v51/verify_v51.py`; see [CLAIMS_V51.md](../CLAIMS_V51.md) and the [README](../README.md#historical-v51-labels).
