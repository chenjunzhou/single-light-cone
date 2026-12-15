# Submission source bundle

`arxiv-source/` is the compact source tree for a TeX submission. It is a byte-identical subset of the [master manuscript](../manuscript/README.md): 10 files are copied unchanged from `manuscript/`, including five figure PDFs. The master directory also contains the compiled paper, its guide, the full set of ten figures and supporting bibliography files.

Both copies are kept for reproducibility. Do not edit `arxiv-source/` independently: `../code/check_navigation.py` asserts that every file beneath it equals the corresponding file in `manuscript/`. The archive as a whole remains the master copy.

This source set corresponds to v1.0.0. Inclusion here does not imply submission to arXiv.
