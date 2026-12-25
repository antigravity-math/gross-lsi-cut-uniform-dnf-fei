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

> **Agent-Readable Summary:** Structured Markdown companion to `paper/main.tex` / `paper/main.pdf` presenting a self-contained elementary proof and unconditional Lean 4 formalization package (`6,138` lines across 2 modules, zero external hypotheses) with exact theorem statements, proof summaries, literature comparisons, and Lean 4 symbol anchors.

## Main Theorems (100% Unconditional in Lean 4)

### Theorem 1.1 — Gross LSI, Coordinate-Cut Bound, and Random-Restriction Reduction
- **Lean 4:** `Standalone/GrossLSICut.lean` (`gross_lsi_one_bit` #L992, `gross_lsi` #L1238, `gross_lsi_fourier` #L1499, `hypercube_edge_isoperimetry` #L1658, `gross_lsi_cut_kl_bound` #L1998, `gross_lsi_cut_bound` #L2171, `gross_lsi_cut_symm` #L2328, `gross_lsi_cut_subset` #L2536, `random_restriction_entropy_reduction` #L2951).
- **Statement:**
  1. $\operatorname{Ent}(v^2) \le 2I(v)$ and $2\eta(p) \le (\ln 2)I(f)$ for $p = \Pr[f = -1]$ (proved via one-bit midpoint induction, tight on subcubes).
  2. For every $A \subseteq [n]$, $H(f) \le \frac{5}{2}I(f) + \mathbb{E}_z[H(f|_{A,z})] + \mathbb{E}_z[H(f|_{A^c,z})]$ (via joint $\eta$-subadditivity, slice Gross LSI on $h_T(x) = \widehat{F_{x,\cdot}}(T)$ and $g_S(y) = \widehat{F_{\cdot,y}}(S)$, exact KL cancellation, and symmetrization).
  3. For every $L \ge 0$, $H(f) \le \frac{5}{2}L\,I(f) + 2^L \mathbb{E}_{\rho \sim \mathcal{R}_{2^{-L}}}[H(f_\rho)]$.

### Theorem 1.2 — Uniform Width-$w$ DNF/CNF & Certificate-Complexity FEI
- **Lean 4:** `Standalone/GrossLSICut.lean` (`entropyDecrement_le_const_mul_negProb` #L3182) and `Standalone/UniformWidthDNFFEI.lean` (`dtree_entropy_le_negDepth` #L689, `cdt_negDepth_le` #L2582, `uniform_width_dnf_fei` #L2669, `uniform_width_cnf_fei` #L2773, `certificate_complexity_fei` #L2797).
- **Statement:** For every $n, w \ge 1$ and every width-$\le w$ signed DNF/CNF or Boolean $f$ with $\min(C_0(f), C_1(f)) \le w$ (zero size, overlap, monotonicity, or $I(f)$ floor assumptions, including rare-activation $\mathrm{AND}_w$ where $I \to 0$ and $H/I \to 4\ln 2$ nats $= 4$ bits),
  $$H(f) \le \left(\frac{5}{2}\lceil\log_2(4w)\rceil + 17\right)I(f).$$
- **Proof mechanism:** Single-bit negative-probability entropy decrement $\Delta_i(g) \le (6 + 4\ln 2 + 4/e)\Pr[g = -1] < 10.25\Pr[g = -1]$, decision-tree induction, canonical decision tree $\mathrm{CDT}$ prefix preservation and three boundary injections $\Phi_1, \Phi_2, \Phi_3$, balanced at $L = \lceil\log_2(4w)\rceil$ ($p = 2^{-L} \le \frac{1}{4w}$).

### Theorem 1.3 — Mixed-Degree $\mathbb{F}_2$-Polynomial FEI
- **Lean 4:** `Standalone/UniformWidthDNFFEI.lean` (`fourierEntropy_le_sum_binEntropy` #L114, `f2_anf_schwartz_zippel` #L355, `f2_poly_fei_mixed` #L416, `f2_poly_fei_deg` #L500, `f2_quadratic_fei` #L536, `f2_cubic_fei` #L557).
- **Statement:** For every $P \in \mathbb{F}_2[x_1,\dots,x_n]$ of degree $\le w$ ($w \ge 1$),
  $$H((-1)^P) \le \sum_{i : D_i(P) \ge 2} 2^{D_i(P)-1} h_e\!\left(2^{-(D_i(P)-1)}\right) I_i((-1)^P) \le ((w - 1)\ln 2 + 1)I((-1)^P),$$
  with $2\ln 2$ nats ($2$ bits) for quadratics and $8\ln 2 - 3\ln 3 \approx 2.2493$ nats ($8 - 3\log_2 3 \approx 3.2451$ bits) for cubics.
- **Literature context:** Potapov (`arXiv:2609.21563`) establishes the sharp $2$-bit bound for all partially bent functions (strictly generalizing $\mathbb{F}_2$-quadratics) and the sharp $4$-bit bound for all plateaued functions. Mergen (2026) establishes the sharp cubic FEI constant $C_3 = \frac{16}{3} - \frac{3}{4}\log_2 9 \approx 2.95589$ bits ($\approx 2.04887$ nats, attained by $(-1)^{x_1 x_2 x_3}$) with exact equality characterization and quantitative stability; Theorem 1.3 provides an elementary, uniform proof and Lean 4 formalization covering arbitrary mixed-degree polynomials of every degree $w \ge 1$.

## Verification

```bash
./scripts/verify.sh
python3 scripts/verify_constants.py
```

## Workflow Disclosure

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
