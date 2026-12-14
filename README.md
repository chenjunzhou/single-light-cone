# Does Low-Energy Physics Force a Single Light Cone? — companion research archive

**Foundations of Spacetime** · `single-light-cone` · 1.0.0 RC2 · manuscript based on v5.9

Junzhou Chen, Sun Yat-sen University · [Request the companion archive](mailto:chenjunzhou@mail.sysu.edu.cn)

The public companion repository is [chenjunzhou/single-light-cone](https://github.com/chenjunzhou/single-light-cone). A Zenodo version archive and permanent DOI have not yet been created. The separate TeX submission package contains only the files needed to build the paper.

## Start here

- Read the [paper](manuscript/main.pdf) or the [source guide](manuscript/README.md).
- Look up a result by number in the [claim–evidence map](CLAIM_EVIDENCE_MAP.md). For instance, [Theorem 3.1 on page 9](manuscript/main.pdf#page=9) uses [these Lean identities](certificates/lean/GoldstoneMatching.lean). The [certificate index](CERTIFICATES.md) describes their scope.
- Inspect the [recorded results](results/full-lean-run-2026-12-14/README.md) without installing any software. The [verification guide](VERIFICATION.md) explains how to repeat the checks.
- Check the [file inventory](SHA256SUMS.txt) after extracting the ZIP. A Git checkout may contain extra files such as `.git` or `.DS_Store`; use the clean archive for verification.

## Verification in brief

The package contains inherited Lean 4 formalizations, SymPy exact checks, numerical quadratures, v5.1 exact/radial checks, data and figure scripts. They cover different claims and have different scopes. **There is no claim that the whole paper is formally verified.** Some new v5.9 arguments are analytic proofs in the manuscript and have no new Lean formalization; scientific interpretation, assumptions, literature priority and applicability remain matters for expert judgment.

The public-release workflow must be run from a fresh extraction. A full local Lean/SymPy/numerical replay is documented in `VERIFICATION.md`; see that guide for dependencies, network requirements, expected outputs and limitations. New replay outputs belong outside this immutable archive.

## Contents

- `manuscript/` — PDF and TeX sources used for this release.
- `certificates/` — Lean 4, SymPy and standard-library checks.
- `code/` and `data/` — numerical replay scripts, inputs and frozen reference outputs.
- `CERTIFICATES.md` — scope of machine checks.
- `CLAIM_EVIDENCE_MAP.md` — claim-by-claim guide across the paper.
 - `VERIFICATION.md` — fresh-extraction replay instructions and recorded platform runs.
- `RIGHTS.md` — distinguishes the code license from manuscript and other research materials.
- `results/full-lean-run-2026-12-14/` — path-sanitized portable snapshots from the full local Tier I–III run.
- `SHA256SUMS.txt` — payload integrity manifest (the manifest excludes itself).

## Citation and license

Suggested citation: Chen, Junzhou, “Does Low-Energy Physics Force a Single Light Cone?”, companion research archive, 1.0.0 RC2 (2026). A permanent DOI and formal citation metadata are not yet assigned. The [MIT License](LICENSE-CODE.md) applies only to the project-authored code files enumerated in that file. The manuscript, figures, prose, data and other non-code research materials are not MIT-licensed; see [RIGHTS.md](RIGHTS.md). Third-party material remains subject to its original rights and terms. The code license is not a journal or arXiv license selection.

## Integrity is not validation

A matching checksum establishes that files match this manifest. It does not establish authorship, correctness of a proof, correctness of the physical model, exhaustive literature priority, or completeness of verification.
