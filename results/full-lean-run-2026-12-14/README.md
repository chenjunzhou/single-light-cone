# Recorded checks for the companion archive

Inspect the [environment and scope](run_metadata.json), [Lean declarations and axioms](tier_i_portable.json), [exact checks](tier_ii_exact.json), [numerical checks](tier_iii_numeric.json), [radial cases](v51_checks.json) and [conditional response](trilemma_checks.json). The [replay guide](../../VERIFICATION.md) gives the commands.

The scientific reports date from 2026-12-14. The [original PDF replay](pdf_build_replay.json) predates the current availability statement. Use the [current replay](../v1.0.0-build.json) for the v1.0.0 PDF. The checksums in this directory cover the reports and this updated guide.

A fresh full verifier run was completed after installing elan and the pinned Lean toolchain. Tier I passed for 56 declarations (54 theorems, 2 definitions), with zero `sorry`, zero custom axioms, and only `Classical.choice`, `Quot.sound`, and `propext` observed. Tiers II/III and the scoped v5.1/trilemma checks also passed. The environment and scope are in `run_metadata.json`.

`tier_i_portable.json` is a path-sanitized Lean audit; raw local logs and `lean_v5_audit.json` are omitted because they can contain machine-local paths. `summary.json` is not included because its payload count describes the pre-snapshot archive; the final release ZIP has its own inventory/hash verification.

Tier III reports 13/26 Binder point-estimate rows outside the point-estimate tolerance. They remain diagnostics under the verifier policy, not independent hard failure criteria; the report includes this limitation. No raw Monte Carlo chains are included.

A PASS here is scoped to the Lean declarations and encoded exact/numerical tests. It is not a proof of the paper as a whole or of its physical interpretation.
