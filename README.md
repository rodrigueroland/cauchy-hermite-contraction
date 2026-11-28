# Cauchy–Hermite Boolean Tensor Contraction: Precision Loss, Dense Factor Bases and Residual Costs

[![Verify Lean 4 & Python](https://github.com/rodrigueroland/cauchy-hermite-contraction/actions/workflows/verify.yml/badge.svg)](https://github.com/rodrigueroland/cauchy-hermite-contraction/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24614957.svg)](https://doi.org/10.5281/zenodo.24614957)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](lean/lean-toolchain)
[![Theorems](https://img.shields.io/badge/Verified%20Statements-45%20(0%20sorry)-brightgreen.svg)](lean/Main.lean)
[![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC%20BY%204.0-lightgrey.svg)](LICENSE)

**Author:** Rodrigue ROLAND · **ORCID:** [0009-0007-1319-7083](https://orcid.org/0009-0007-1319-7083)  
**DOI:** [10.5281/zenodo.24614957](https://doi.org/10.5281/zenodo.24614957) · **Manuscript:** [`paper/cauchy_hermite_thresholds.pdf`](paper/cauchy_hermite_thresholds.pdf) (15 pages, 28 November 2026)

---

## Overview

This repository accompanies the preprint **"Cauchy–Hermite Boolean tensor contraction: precision loss, dense factor bases and residual costs"**. It investigates how sharply interpolation, packing, factor-base coverage, and deterministic residual accounting tighten:

1. the **Cauchy–Hermite Boolean tensor contraction framework** (OpenAI, Appendix D), and
2. its **deterministic discrete-logarithm reduction** (Liu, Zhang, and Ren, IACR ePrint 2026/3020).

All **45 core mathematical statements** are mechanically verified in **pure Lean 4.36.0** with **zero `sorry`**, **zero custom axioms**, and **zero external dependencies** (no Mathlib), and every finite threshold and baseline comparison is reproduced by a standard-library Python 3.11+ script using exact integer and rational arithmetic.

---

## Main Results

- **Exact 2-adic Hermite loss & optimal taper (Section 3):** The published $+8M(a+1)$ jet-shift penalty cancels identically at every active Hermite node, and the published leading precision coefficient $24/u$ improves by an asymptotic factor of $4$ to the globally optimal profile
  $$\Lambda_{\mathrm{opt}}(u) = \frac{36 \cdot 4^{u-1}}{(6u+4)\,4^{u-1} - 1}.$$
- **Sharper one-step contraction witnesses (Sections 4–5):** Combining active-only labeling in $[r]^u$, per-family packet rounding, globally optimal group count $r=9$ ($r=8$ among powers of two), and two-pass absolute-threshold bipartite labeling lowers the exact integer one-step wire exponent $w = \log_2 M$ by **$71.9\times$ to $144.6\times$** compared to the published Appendix D constants ($r=64, u=2\,402, a=4\,804$):

| Groups $r$ | Left degree $\Delta_L$ | Published $w_{\mathrm{pub}}$ | New $w$ ($P_0 \le M$) | New $w$ ($P_0 \le 10M$) | Wire-exponent gain |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $9$ | $\le 3$ | $115\,299$ | $1\,595$ | $1\,598$ | **$72.3\times$** |
| $8$ | $\le 3$ | $115\,299$ | $1\,604$ | $1\,608$ | **$71.9\times$** |
| $9$ | $\le M^{3/4}$ | $461\,188$ | $3\,190$ | $3\,190$ | **$144.6\times$** |
| $9$ | $\le M^{9/10}$ | $1\,152\,970$ | $7\,973$ | $7\,973$ | **$144.6\times$** |

- **Dense factor-base coverage with diagonal collisions (Section 6.1):** Directly from the collision and variance moments of Liu, Zhang, and Ren, once $q \ge 64 E^2 m$, $q^m \ge 8 E g$ ($E = 6m+4$), and the sampling population has at least $8E$ elements, there exists a seed whose factor-base sumset covers strictly more than $1 - 1/(6m+4)$ of the group. This halves the Stage II lookup boundary from $4m$ to $2m$ tables and halves the nonnegative filter degree from $8m+2$ to $4m$.
- **Exact regular residual multigraph & finite bit-operation ledger (Section 6.2):** A deterministic cyclic assignment of padded boundary ports eliminates probabilistic balancing variance on the residual multigraph. Accounting explicitly for stopped-tensor entry evaluations and digit reconstructions preserves the conditional $2^{O(b/\sqrt{\log\log b})}$ asymptotic bound while isolating the exact per-call cost budget $t_{\max}$ needed for finite bit-operation crossover below $2^{b/2}$ (distinguishing total bit operations from mode-only projections such as $\log_2\log_2 b \approx 24\,916.634571$).

---

## Repository Structure

```text
.
├── paper/
│   ├── cauchy_hermite_thresholds.pdf     # Compiled manuscript (15 pages)
│   ├── cauchy_hermite_thresholds.tex     # Main LaTeX source
│   ├── cauchy_hermite_numbers.tex        # Auto-generated macros from exact verifier
│   ├── cauchy_hermite_thresholds.bbl     # Precompiled bibliography
│   └── references.bib                    # BibTeX references
├── lean/
│   ├── lean-toolchain                    # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                     # Standalone build config (no external deps)
│   ├── lake-manifest.json                # Empty dependency lockfile
│   ├── CauchyHermiteBounds.lean          # Root library import
│   ├── Main.lean                         # #print axioms audit for all 45 statements
│   └── CauchyHermiteBounds/
│       ├── TaperedHermite.lean           # 10 theorems (Legendre, cancellation, taper)
│       ├── MajorityHomomorphism.lean     #  3 theorems (majority hom. & filter soundness)
│       ├── GroupOptimumAndChernoff.lean  # 11 theorems (r=8/9 optimum, Chernoff, pairing)
│       └── CoverageAndResidual.lean      # 21 theorems (Stage I coverage, cyclic residual, t_max)
├── scripts/
│   └── verify_pass8_cauchy_hermite_thresholds.py  # Exact stdlib Python 3.11+ verifier
├── data/
│   └── cauchy_hermite_thresholds.json    # Machine-readable verification output
├── CITATION.cff
└── LICENSE
```

---

## Reproducing All Proofs & Numbers

### 1. Lean 4.36.0 Formalization (45 statements, zero external dependencies)

Install [`elan`](https://github.com/leanprover/elan) (which automatically fetches `leanprover/lean4:v4.36.0` from `lean/lean-toolchain`), then run:

```bash
cd lean
lake build
lake exe verify_axioms
```

Every theorem's exact axiom footprint is printed during compilation of `Main.lean`:
- **34 statements** depend only on standard propositional/quotient axioms (`propext`, `Quot.sound`), or no axioms at all.
- **11 statements** in `CoverageAndResidual.lean` additionally use standard `Classical.choice`.
- **0 `sorry`**, **0 custom axioms**.

To run the independent kernel re-checker (`leanchecker`):

```bash
cd lean
lake env leanchecker CauchyHermiteBounds
```

### 2. Exact Python Verification (Standard Library Only)

Requires Python 3.11+ with no third-party packages:

```bash
python scripts/verify_pass8_cauchy_hermite_thresholds.py \
  --output data/cauchy_hermite_thresholds.json \
  --tex-output paper/cauchy_hermite_numbers.tex
```

### 3. Compiling the Manuscript from Source

```bash
cd paper
pdflatex -interaction=nonstopmode cauchy_hermite_thresholds.tex
pdflatex -interaction=nonstopmode cauchy_hermite_thresholds.tex
```

---

## Citation

If you use this paper or formalization, please cite:

```bibtex
@misc{Roland2026CauchyHermite,
  author       = {Rodrigue ROLAND},
  title        = {Cauchy--Hermite Boolean tensor contraction: precision loss, dense factor bases and residual costs},
  year         = {2026},
  month        = nov,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.24614957},
  url          = {https://doi.org/10.5281/zenodo.24614957}
}
```

## License

- Code, Lean 4 proofs, scripts, and data: **MIT License**
- Manuscript and LaTeX sources (`paper/`): **CC BY 4.0**
