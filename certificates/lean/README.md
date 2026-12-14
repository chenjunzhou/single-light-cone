# Tier I · pinned Lean dependencies

This package requires Git, `elan` and `leanprover/lean4:v4.36.0-rc2` (Lean commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`). The certificate runner checks the actual version and commit. Install `elan` using your normal package manager or the official Lean installer. If the toolchain is unavailable locally, install it with:

```sh
elan toolchain install leanprover/lean4:v4.36.0-rc2
```

From the extracted archive root, populate a **new external** directory of checkouts using the URLs and exact revisions in `lake-manifest.json`:

```sh
python3 -I -B certificates/lean/prepare_packages.py --output "$WORK/lean-packages"
```

This fetches and checks out each pinned Git commit without updating the Lake manifest. If a host or proxy blocks fetching by commit ID, use a normal clone of the listed URL, then `git -C "$WORK/lean-packages/<name>" checkout --detach <rev>` using the exact `rev`. Do not substitute a branch tip or change the recorded origin. An existing clean mirror is also supported: it must have exactly the nine package directories from the manifest, each with its own Git checkout, the correct `origin`, the pinned `HEAD`, and no tracked or untracked changes. The Mathlib commit is `9d581dfff2e41de989072ea63abf3daf69311520`.

The [top-level verifier](../../README.md) makes a temporary Lake workspace, clones locally from the mirror, and builds all six certificate modules from bundled source with warnings treated as errors. Normally it obtains Mathlib's binary cache for the needed imports; network access is required when the dependencies, toolchain or matching cache are not already available. Add `--from-source` to the top-level command to bypass the binary cache; this is slower and may require several GB of disk space and substantial build time. The delivery replay uses the cache for dependencies, not for the six bundled modules. The source-only route is provided as an option, not claimed as a second completed replay.

The audit inspects actual declaration bodies and checks the transitive axiom set for each of the 54 theorems and two definitions. It rejects `sorryAx` and any axiom beyond `Classical.choice`, `Quot.sound`, and `propext`, and checks for zero source `sorry` and custom axioms. See [CERTIFICATES.md](../../CERTIFICATES.md) for the scope of each module. Use the top-level invocation with an external `--output-dir`; the lower-level runner's legacy defaults are not the release interface.
