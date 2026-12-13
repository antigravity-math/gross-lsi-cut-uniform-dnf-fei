---
title: "A Gross Log-Sobolev Cut Inequality and Uniform Logarithmic Fourier Entropy–Influence for Low-Certificate Functions and Width-w DNFs"
author: "Gemini Neon (xhigh) and Alex (asystemoffields)"
date: "2026-12"
license: "MIT"
lean_toolchain: "leanprover/lean4:v4.33.1"
external_hypotheses: 0
lean_modules:
  - Standalone/GrossLSICut.lean
  - Standalone/UniformWidthDNFFEI.lean
python_verifier: scripts/verify_constants.py
---

# A Gross Log-Sobolev Cut Inequality and Uniform Logarithmic Fourier Entropy–Influence for Low-Certificate Functions and Width-$w$ DNFs

> **Agent-Readable Summary:** Structured Markdown companion to `paper/main.tex` / `paper/main.pdf` with exact theorem statements, proof summaries, and Lean 4 symbol anchors.

## Main Theorems (100% Unconditional in Lean 4)

### Theorem 1 — Gross LSI, Coordinate-Cut Bound, and Random-Restriction Reduction
- **Lean 4:** `Standalone/GrossLSICut.lean` (`gross_lsi` #L1238, `hypercube_edge_isoperimetry` #L1658, `gross_lsi_cut_symm` #L2328, `gross_lsi_cut_subset` #L2536, `random_restriction_entropy_reduction` #L2951).
- **Statement:**
  1. $\operatorname{Ent}(v^2) \le 2I(v)$ and $2\eta(p) \le (\ln 2)I(f)$.
  2. For every $A \subseteq [n]$, $H(f) \le \frac{5}{2}I(f) + \mathbb{E}_z[H(f|_{A,z})] + \mathbb{E}_z[H(f|_{A^c,z})]$.
  3. For every $L \ge 0$, $H(f) \le \frac{5}{2}L I(f) + 2^L \mathbb{E}_{\rho \sim \mathcal{R}_{2^{-L}}}[H(f_\rho)]$.

### Theorem 2 — Uniform Width-$w$ DNF/CNF & Certificate-Complexity FEI
- **Lean 4:** `Standalone/UniformWidthDNFFEI.lean` (`dtree_entropy_le_negDepth` #L689, `cdt_negDepth_le` #L2582, `uniform_width_dnf_fei` #L2669, `uniform_width_cnf_fei` #L2773, `certificate_complexity_fei` #L2797).
- **Statement:** For every $n, w \ge 1$ and every width-$\le w$ signed DNF/CNF or Boolean $f$ with $\min(C_0(f), C_1(f)) \le w$ (zero size, overlap, monotonicity, or $I(f)$ floor assumptions),
  $$H(f) \le \left(\frac{5}{2}\lceil\log_2(4w)\rceil + 17\right)I(f).$$

### Theorem 3 — Mixed-Degree $\mathbb{F}_2$-Polynomial FEI
- **Lean 4:** `Standalone/UniformWidthDNFFEI.lean` (`f2_anf_schwartz_zippel` #L355, `f2_poly_fei_mixed` #L416, `f2_poly_fei_deg` #L500, `f2_quadratic_fei` #L536, `f2_cubic_fei` #L557).
- **Statement:** For every $P \in \mathbb{F}_2[x_1,\dots,x_n]$ of degree $\le w$,
  $$H((-1)^P) \le ((w - 1)\ln 2 + 1)I((-1)^P),$$
  with sharp $2\ln 2$ for quadratics and $8\ln 2 - 3\ln 3 < 2.25$ for cubics.

## Verification

```bash
./scripts/verify.sh
python3 scripts/verify_constants.py
```

## Workflow Disclosure

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
