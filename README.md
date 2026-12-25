# A Gross Log-Sobolev Cut Inequality and Uniform Logarithmic Fourier Entropy–Influence for Low-Certificate Functions and Width-$w$ DNFs

Self-contained elementary proof and unconditional Lean 4 formalization package (**zero external hypotheses**, `6,138` lines across two modules) with deterministic Python verification for:
1. Hypercube Gross log-Sobolev inequality, exact edge isoperimetry, universal coordinate-cut bound, and random-restriction entropy reduction;
2. Uniform width-$w$ signed DNF/CNF and certificate-complexity Fourier entropy–influence down to $I(f) \to 0$;
3. Elementary mixed-degree $\mathbb{F}_2$-polynomial Fourier entropy–influence (with explicit quadratic and cubic constants).

**Paper:** [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Agent-Readable Markdown](paper/PAPER.md)  
**Authorship:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**License:** MIT ([LICENSE](LICENSE))  
**Toolchain:** Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`)

---

## Main Results (100% Unconditional in Lean 4)

1. **Theorem 1.1 — Hypercube Gross LSI, Edge Isoperimetry, & Coordinate-Cut Reduction (`gross_lsi`, `hypercube_edge_isoperimetry`, `gross_lsi_cut_symm`, `random_restriction_entropy_reduction`):** Proves Gross's log-Sobolev inequality $\operatorname{Ent}(v^2) \le 2 I(v)$ and exact edge isoperimetry $2\eta(p) \le (\ln 2) I(f)$ from scratch, yielding the coordinate-cut bound $\Delta(F; X, Y) \le \frac{5}{2} I(F)$ and random-restriction reduction
   $$H(f) \le \frac{5}{2} L\,I(f) + 2^L \mathbb{E}_{\rho \sim \mathcal{R}_{2^{-L}}}[H(f_\rho)].$$
2. **Theorem 1.2 — Uniform Width-$w$ DNF/CNF & Certificate-Complexity FEI (`uniform_width_dnf_fei`, `uniform_width_cnf_fei`, `certificate_complexity_fei`):** For every $n, w \ge 1$ and every width-$\le w$ signed DNF/CNF or Boolean $f$ with $\min(C_0(f), C_1(f)) \le w$ (with no size, overlap, monotonicity, or $I(f)$ lower-bound assumptions),
   $$H(f) \le \left(\frac{5}{2}\lceil\log_2(4w)\rceil + 17\right) I(f).$$
3. **Theorem 1.3 — Mixed-Degree $\mathbb{F}_2$-Polynomial FEI (`f2_poly_fei_mixed`, `f2_poly_fei_deg`, `f2_quadratic_fei`, `f2_cubic_fei`):** For every $P \in \mathbb{F}_2[x_1, \dots, x_n]$ of degree $\le w$ ($w \ge 1$),
   $$H((-1)^P) \le ((w - 1)\ln 2 + 1)\,I((-1)^P),$$
   yielding $2\ln 2$ nats ($2$ bits) for quadratics and $8\ln 2 - 3\ln 3 \approx 2.2493$ nats ($3.2451$ bits) for cubics. *(Literature context: Potapov [`arXiv:2609.21563`] proves sharp $2$-bit and $4$-bit bounds for partially bent and plateaued functions, respectively, and Mergen [2026] establishes the sharp cubic constant $C_3 = \frac{16}{3} - \frac{3}{4}\log_2 9 \approx 2.9559$ bits; Theorem 1.3 provides an elementary, uniform proof and Lean 4 formalization covering all degrees $w \ge 1$.)*

---

## Theorem-to-Lean Index

Total: `6,138` lines across 2 modules, **0 external hypotheses**, `0` `sorry`, `0` custom `axiom` declarations, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### [`Standalone/GrossLSICut.lean`](Standalone/GrossLSICut.lean) (`3,278` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| One-bit Gross LSI | `Standalone.GrossLSICut.gross_lsi_one_bit` | [`GrossLSICut.lean#L992`](Standalone/GrossLSICut.lean#L992) |
| $n$-bit Gross LSI | `Standalone.GrossLSICut.gross_lsi` | [`GrossLSICut.lean#L1238`](Standalone/GrossLSICut.lean#L1238) |
| Fourier form of Gross LSI | `Standalone.GrossLSICut.gross_lsi_fourier` | [`GrossLSICut.lean#L1499`](Standalone/GrossLSICut.lean#L1499) |
| Exact hypercube edge isoperimetry | `Standalone.GrossLSICut.hypercube_edge_isoperimetry` | [`GrossLSICut.lean#L1658`](Standalone/GrossLSICut.lean#L1658) |
| Coordinate-cut KL bound | `Standalone.GrossLSICut.gross_lsi_cut_kl_bound` | [`GrossLSICut.lean#L1998`](Standalone/GrossLSICut.lean#L1998) |
| Coordinate-cut bound | `Standalone.GrossLSICut.gross_lsi_cut_bound` | [`GrossLSICut.lean#L2171`](Standalone/GrossLSICut.lean#L2171) |
| Symmetric coordinate-cut bound ($\frac{5}{2} I$) | `Standalone.GrossLSICut.gross_lsi_cut_symm` | [`GrossLSICut.lean#L2328`](Standalone/GrossLSICut.lean#L2328) |
| Arbitrary subset coordinate-cut bound | `Standalone.GrossLSICut.gross_lsi_cut_subset` | [`GrossLSICut.lean#L2536`](Standalone/GrossLSICut.lean#L2536) |
| Universal random-restriction entropy reduction | `Standalone.GrossLSICut.random_restriction_entropy_reduction` | [`GrossLSICut.lean#L2951`](Standalone/GrossLSICut.lean#L2951) |
| Entropy decrement negative-probability bound | `Standalone.GrossLSICut.entropyDecrement_le_const_mul_negProb` | [`GrossLSICut.lean#L3182`](Standalone/GrossLSICut.lean#L3182) |

### [`Standalone/UniformWidthDNFFEI.lean`](Standalone/UniformWidthDNFFEI.lean) (`2,860` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Fourier entropy vs. binary entropy sum | `Standalone.UniformWidthDNFFEI.fourierEntropy_le_sum_binEntropy` | [`UniformWidthDNFFEI.lean#L114`](Standalone/UniformWidthDNFFEI.lean#L114) |
| $\mathbb{F}_2$-ANF Schwartz–Zippel lemma | `Standalone.UniformWidthDNFFEI.f2_anf_schwartz_zippel` | [`UniformWidthDNFFEI.lean#L355`](Standalone/UniformWidthDNFFEI.lean#L355) |
| Mixed-degree $\mathbb{F}_2$-polynomial FEI | `Standalone.UniformWidthDNFFEI.f2_poly_fei_mixed` | [`UniformWidthDNFFEI.lean#L416`](Standalone/UniformWidthDNFFEI.lean#L416) |
| Degree-$w$ $\mathbb{F}_2$-polynomial FEI | `Standalone.UniformWidthDNFFEI.f2_poly_fei_deg` | [`UniformWidthDNFFEI.lean#L500`](Standalone/UniformWidthDNFFEI.lean#L500) |
| Sharp quadratic $\mathbb{F}_2$-polynomial FEI | `Standalone.UniformWidthDNFFEI.f2_quadratic_fei` | [`UniformWidthDNFFEI.lean#L536`](Standalone/UniformWidthDNFFEI.lean#L536) |
| Elementary cubic $\mathbb{F}_2$-polynomial FEI | `Standalone.UniformWidthDNFFEI.f2_cubic_fei` | [`UniformWidthDNFFEI.lean#L557`](Standalone/UniformWidthDNFFEI.lean#L557) |
| Decision-tree negative-depth entropy bound | `Standalone.UniformWidthDNFFEI.dtree_entropy_le_negDepth` | [`UniformWidthDNFFEI.lean#L689`](Standalone/UniformWidthDNFFEI.lean#L689) |
| Canonical decision-tree negative-depth bound | `Standalone.UniformWidthDNFFEI.cdt_negDepth_le` | [`UniformWidthDNFFEI.lean#L2582`](Standalone/UniformWidthDNFFEI.lean#L2582) |
| Uniform width-$w$ signed DNF FEI | `Standalone.UniformWidthDNFFEI.uniform_width_dnf_fei` | [`UniformWidthDNFFEI.lean#L2669`](Standalone/UniformWidthDNFFEI.lean#L2669) |
| Uniform width-$w$ signed CNF FEI | `Standalone.UniformWidthDNFFEI.uniform_width_cnf_fei` | [`UniformWidthDNFFEI.lean#L2773`](Standalone/UniformWidthDNFFEI.lean#L2773) |
| Certificate-complexity $\min(C_0, C_1) \le w$ FEI | `Standalone.UniformWidthDNFFEI.certificate_complexity_fei` | [`UniformWidthDNFFEI.lean#L2797`](Standalone/UniformWidthDNFFEI.lean#L2797) |

---

## Verification & Reproduction

```bash
lake exe cache get
lake build
./scripts/verify.sh
python3 scripts/verify_constants.py
```

### Workflow Note

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
