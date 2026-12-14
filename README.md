# Does Low-Energy Physics Force a Single Light Cone? — companion research archive

**Foundations of Spacetime** · `single-light-cone` · 1.0.0 RC3 · manuscript based on v5.9

> **[Download RC3](https://github.com/chenjunzhou/single-light-cone/releases/tag/v1.0.0-rc3).** This release updates Figures 3 and 5, bibliography links and archive documentation. The scientific results are unchanged from RC2.

Junzhou Chen, Sun Yat-sen University · [Contact](mailto:chenjunzhou@mail.sysu.edu.cn)

The public companion repository is [chenjunzhou/single-light-cone](https://github.com/chenjunzhou/single-light-cone). The released version is the RC3 GitHub prerelease; no public Zenodo version archive or permanent DOI has been issued. The separate TeX submission package contains only the files needed to build the paper.

## Start here

- Read the [paper](manuscript/main.pdf) or the [source guide](manuscript/README.md).
- Look up a result by number in the [claim–evidence map](CLAIM_EVIDENCE_MAP.md). For instance, [Theorem 3.1 on page 9](manuscript/main.pdf#page=9) uses [these Lean identities](certificates/lean/GoldstoneMatching.lean). The [certificate index](CERTIFICATES.md) describes their scope.
- Inspect the [recorded results](results/full-lean-run-2026-12-14/README.md) without installing any software. The [verification guide](VERIFICATION.md) explains how to repeat the checks.
- Check the [file inventory](SHA256SUMS.txt) after extracting the ZIP. A Git checkout may contain extra files such as `.git` or `.DS_Store`; use the clean archive for verification.

## Verification in brief

The package contains inherited Lean 4 formalizations, SymPy exact checks, numerical quadratures, v5.1 exact/radial checks, data and figure scripts. They cover different claims and have different scopes. **There is no claim that the whole paper is formally verified.** Some new v5.9 arguments are analytic proofs in the manuscript and have no new Lean formalization; scientific interpretation, assumptions, literature priority and applicability remain matters for expert judgment.

The verification workflow must be run from a fresh extraction. A full local Lean/SymPy/numerical replay is documented in `VERIFICATION.md`; see that guide for dependencies, network requirements, expected outputs and limitations. New replay outputs belong outside this immutable archive.

## Contents

| Entry | What it is |
| --- | --- |
| [manuscript/](manuscript/README.md) | Master manuscript sources, bibliography, figures and the compiled 37-page `manuscript/main.pdf`. |
| [submission/](submission/README.md) | Byte-identical 10-file source subset for a TeX submission; its README explains the relation to `manuscript/`. |
| [CLAIM_EVIDENCE_MAP.md](CLAIM_EVIDENCE_MAP.md) | Numbered results mapped to proof context and evidence. |
| [CERTIFICATES.md](CERTIFICATES.md) and [certificates/](certificates/) | Scope and files of the machine checks: Lean 4, SymPy exact, numerical and finite analytic certificates. |
| [VERIFICATION.md](VERIFICATION.md) | Fresh-extraction commands, dependencies, recorded runs and scope. |
| [CLAIMS_V51.md](CLAIMS_V51.md) | Analytic arguments and finite checks associated with the inherited v5.1 layer (a historical label; see below). |
| [code/](code/) | Replay, numerical and navigation helpers. |
| [data/](data/README.md) | Shared inputs, pinned references, generated figure data and provenance; see its README. |
| [FIGURES.md](FIGURES.md) | Figure input map, data provenance and regeneration procedure. |
| [results/](results/) | Recorded runs and build reports; start with [the full-run guide](results/full-lean-run-2026-12-14/README.md). |
| [references/](references/README.md) | Supplementary working bibliography; the manuscript bibliography is `manuscript/references.bib`. |
| [RIGHTS.md](RIGHTS.md) and [LICENSE-CODE.md](LICENSE-CODE.md) | Rights notices and the code-only MIT license. |
| [verify.py](verify.py) and [BUILD_REPLAY.py](BUILD_REPLAY.py) | Top-level verifier and manuscript-build replay entry points. |
| [requirements.txt](requirements.txt) | Python dependency pins. |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 manifest for the payload; the manifest does not list itself. |

## Historical v51 labels

The `v51` in `CLAIMS_V51.md`, `data/v51_source/`, `certificates/v51/` and a few TeX labels is an inherited calculation label, not the version of this archive (1.0.0 RC3; manuscript v5.9). Those files are kept byte-for-byte so the verification trail remains intact. Run the current v5.1 check from the archive root with `python3 -I -B certificates/v51/verify_v51.py`. `data/v51_source/verify.py` is an earlier copy kept for provenance, not the main verification entry point; `data/v51_source/SHA256SUMS.txt` pertains only to that frozen subdirectory.

## Citation and license

Suggested citation: Chen, Junzhou, “Does Low-Energy Physics Force a Single Light Cone?”, companion research archive, 1.0.0 RC3 (2026). A permanent DOI and formal citation metadata are not yet assigned. The [MIT License](LICENSE-CODE.md) applies only to the project-authored code files enumerated in that file. The manuscript, figures, prose, data and other non-code research materials are not MIT-licensed; see [RIGHTS.md](RIGHTS.md). Third-party material remains subject to its original rights and terms. The code license is not a journal or arXiv license selection.

## Integrity is not validation

A matching checksum establishes that files match this manifest. It does not establish authorship, correctness of a proof, correctness of the physical model, exhaustive literature priority, or completeness of verification.
