import Standalone.GrossLSICut

/-!
# Uniform Width-`w` Signed DNF/CNF & Certificate-Complexity FEI (`Theorem R5-1`),
  Self-Bootstrapped Unit-Propagation (`Theorem 6A-1`), and Mixed-Degree `𝔽₂`-Polynomial FEI (`Theorem 6B-0`)

This file is 100% self-contained inside `Standalone/` (importing ONLY `Standalone.GrossLSICut`,
zero external hypotheses, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`).

Main verified theorems:
- **Part I — Mixed-Degree `𝔽₂`-Polynomial FEI (`fei-xhigh-parity` Theorem 6B-0):**
  - `f2_anf_schwartz_zippel`: Any nonzero `𝔽₂`-polynomial `P` of degree `≤ d` satisfies `ℙ(P = 1) ≥ 2^{-d}`.
  - `fourierEntropy_le_sum_binEntropy`: Shannon subadditivity `H(f) ≤ ∑_i h_e(I_i(f))`.
  - `f2_poly_fei_mixed`: `H((-1)^P) ≤ ∑_{i : D_i(P) ≥ 2} 2^{D_i(P)-1} h_e(2^{-(D_i(P)-1)}) I_i((-1)^P)`.
  - `f2_poly_fei_deg`: `H((-1)^P) ≤ ((w - 1) log 2 + 1) I((-1)^P)` for every `deg(P) ≤ w` (`w ≥ 1`).
  - `f2_quadratic_fei`: Sharp `H((-1)^P) ≤ (2 log 2) I((-1)^P)` for ALL `𝔽₂`-quadratics!
  - `f2_cubic_fei`: `H((-1)^P) ≤ (8 log 2 - 3 log 3) I((-1)^P)` (`< 2.25 I`) for ALL `𝔽₂`-cubics!

- **Part II — 100% Uniform `((5/2) ⌈log₂(4w)⌉ + 17) I(f)` FEI for ALL Width-`≤ w` Signed DNFs/CNFs
  and ALL `min(C₀(f), C₁(f)) ≤ w` (`fei-xhigh-cuts` Theorem R5-1, sharpened via `10.25 q₀`):**
  - `dtree_entropy_le_negDepth`: Sharpened `Lemma R5-1.1`:
    `H(T.eval) ≤ (6 + 4 log 2 + 4 / e) · 𝔼[1_{T(x) = -1} · depth_T(x)]` (`< 10.25 · 𝔼[...]`).
  - `cdt_negDepth_le`: `Lemma R5-1.2` (Canonical-Path Boundary Injections `Φ₁, Φ₂, Φ₃`):
    `𝔼_{x, F ~ Bern(p)^n}[1_{f(x) = -1} · depth_{CDT(f|_{x_{Fᶜ}})}(x)] ≤ (1/2 + (1 + 2(w-1)p/(1-p)) (1+p)^{w-1}/2) p I(f)`.
  - `uniform_width_dnf_fei` & `uniform_width_cnf_fei`: For EVERY `n, w ≥ 1` and EVERY width-`≤ w`
    signed DNF or CNF `f` (zero overlap, occurrence, size, monotonicity, or `I(f)` lower-bound assumptions):
    `H(f) ≤ ((5 / 2) * Nat.clog 2 (4 * w) + 17) * I(f) ≤ ((5 / 2) * Nat.clog 2 (4 * w) + 30) * I(f)`.
  - `certificate_complexity_fei`: For EVERY Boolean `f : Cube n → ℝ` with `C₀(f) ≤ w` or `C₁(f) ≤ w`:
    `H(f) ≤ ((5 / 2) * Nat.clog 2 (4 * w) + 17) * I(f)`.
-/

open scoped BigOperators Classical
open Finset Standalone.GrossLSICut

namespace Standalone.UniformWidthDNFFEI

/-! ## Part I: Mixed-Degree `𝔽₂`-Polynomial FEI (`fei-xhigh-parity` Theorem 6B-0) -/

/-- Binary Shannon entropy `h_e(t) = η(t) + η(1 - t)` (in nats). -/
noncomputable def binEntropy (t : ℝ) : ℝ :=
  eta t + eta (1 - t)

lemma binEntropy_zero : binEntropy 0 = 0 := by simp [binEntropy, eta]
lemma binEntropy_one : binEntropy 1 = 0 := by simp [binEntropy, eta]

lemma binEntropy_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ binEntropy t :=
  add_nonneg (eta_nonneg ht0 ht1) (eta_nonneg (by linarith) (by linarith))

lemma binEntropy_le_mul_log_add_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    binEntropy t ≤ t * (Real.log (1 / t) + 1) := by
  unfold binEntropy
  have h1 : eta (1 - t) ≤ t := by
    have := eta_le_one_sub (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)
    linarith
  have h2 : eta t = t * Real.log (1 / t) := by
    unfold eta; rw [Real.log_div one_ne_zero ht0.ne', Real.log_one]; ring
  linarith

/-- `t ↦ h_e(t) / t` is antitone on `(0, 1]`. -/
lemma binEntropy_div_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    binEntropy b / b ≤ binEntropy a / a := by
  let g : ℝ → ℝ := fun t => binEntropy t / t
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hc1 : ContinuousAt (fun s : ℝ => eta s) t := by
      have heq : (fun s : ℝ => eta s) = fun s => -(s * Real.log s) :=
        funext fun s => by unfold eta; ring
      rw [heq]
      exact (Real.continuous_mul_log.continuousAt).neg
    have hc2 : ContinuousAt (fun s : ℝ => eta (1 - s)) t := by
      have heq : (fun s : ℝ => eta (1 - s)) = fun s => -((1 - s) * Real.log (1 - s)) :=
        funext fun s => by unfold eta; ring
      rw [heq]
      exact ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousAt).neg
    exact ((hc1.add hc2).div continuousAt_id ht0).continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (Real.log (1 - t) / t ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hd_log : HasDerivAt (fun s : ℝ => -Real.log s) (-(1 / t)) t := by
      simpa [one_div] using (Real.hasDerivAt_log ht0.ne').fun_neg
    have hd_rat : HasDerivAt (fun s : ℝ => (1 - s) / s) (-1 / t ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      refine (h1.fun_div (hasDerivAt_id' t) ht0.ne').congr_deriv ?_
      field_simp [ht0.ne']; ring
    have hd_l1m : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      exact h1.log h1mt.ne'
    have hd_prod := hd_rat.fun_mul hd_l1m
    have hd_sum := hd_log.fun_sub hd_prod
    have hfg : ∀ᶠ s in nhds t, g s = -Real.log s - ((1 - s) / s) * Real.log (1 - s) := by
      filter_upwards [eventually_ne_nhds ht0.ne'] with s hs
      dsimp [g, binEntropy, eta]
      field_simp [hs]; ring
    refine (hd_sum.congr_of_eventuallyEq hfg).congr_deriv ?_
    field_simp [ht0.ne', h1mt.ne']; ring
  have hanti : AntitoneOn g (Set.Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hg_cont
    · rw [interior_Ioc]
      intro t ht; exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      rw [(hg_deriv t ht).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
        (sq_nonneg t)
  exact hanti ⟨ha, hab.trans hb⟩ ⟨lt_of_lt_of_le ha hab, hb⟩ hab

/-- **Shannon Subadditivity of Fourier Entropy**:
    For every Boolean `f : Cube n → ℝ`, `H(f) ≤ ∑ i : Fin n, h_e(I_i(f))`. -/
theorem fourierEntropy_le_sum_binEntropy {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    fourierEntropy f ≤ ∑ i : Fin n, binEntropy (influence i f) := by
  let p : Finset (Fin n) → ℝ := fun S => (fourierCoeff f S) ^ 2
  let a : Fin n → ℝ := fun i => influence i f
  let q : Finset (Fin n) → ℝ := fun S => ∏ i : Fin n, if i ∈ S then a i else 1 - a i
  have hp_sum : ∑ S : Finset (Fin n), p S = 1 := parseval_boolean hf
  have ha_eq : ∀ i : Fin n, a i = ∑ S : Finset (Fin n), if i ∈ S then p S else 0 := fun i => by
    dsimp [a, p]; rw [influence_eq_sum_fourierCoeff_sq, sum_filter]
  have h1ma_eq : ∀ i : Fin n, 1 - a i = ∑ S : Finset (Fin n), if i ∉ S then p S else 0 := by
    intro i
    have hsplit : ∑ S : Finset (Fin n), (if i ∈ S then p S else 0) +
        ∑ S : Finset (Fin n), (if i ∉ S then p S else 0) = 1 := by
      rw [← sum_add_distrib, ← hp_sum]
      refine sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
    rw [ha_eq i]; linarith
  have ha0 : ∀ i, 0 ≤ a i := fun i => influence_nonneg i f
  have ha1 : ∀ i, a i ≤ 1 := fun i => by
    have : 0 ≤ 1 - a i := by
      rw [h1ma_eq i]
      exact sum_nonneg fun S _ => by dsimp only [p]; split_ifs <;> positivity
    linarith
  have hq_sum : ∑ S : Finset (Fin n), q S = 1 := by
    have h := Finset.prod_add (s := (univ : Finset (Fin n))) (f := a) (g := fun i => 1 - a i)
    have h1 : ∏ i : Fin n, (a i + (1 - a i)) = (1 : ℝ) := prod_eq_one fun i _ => by ring
    rw [h1] at h
    rw [h]
    have hp_univ : (univ : Finset (Fin n)).powerset = univ := by ext S; simp
    rw [hp_univ]
    refine sum_congr rfl fun S _ => ?_
    dsimp [q]
    rw [prod_ite]
    congr 1
    · congr 1; ext i; simp
    · congr 1; ext i; simp
  have habs : ∀ S : Finset (Fin n), p S ≠ 0 → 0 < q S := by
    intro S hpne
    have hppos : 0 < p S := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hpne)
    refine prod_pos fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [if_pos hi, ha_eq i]
      have hle := single_le_sum (f := fun T => if i ∈ T then p T else 0)
        (fun T _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (mem_univ S)
      rw [if_pos hi] at hle; linarith
    · rw [if_neg hi, h1ma_eq i]
      have hle := single_le_sum (f := fun T => if i ∉ T then p T else 0)
        (fun T _ => by dsimp only [p]; split_ifs <;> positivity) (mem_univ S)
      rw [if_pos hi] at hle; linarith
  have hkl : 0 ≤ klDiv p q :=
    klDiv_nonneg (fun _ => sq_nonneg _)
      (fun S => prod_nonneg fun i _ => by split_ifs <;> linarith [ha0 i, ha1 i])
      hp_sum hq_sum habs
  have hkl_eq : klDiv p q = (∑ i : Fin n, binEntropy (a i)) - fourierEntropy f := by
    unfold klDiv fourierEntropy
    have hsplit : ∑ S : Finset (Fin n), (if p S = 0 then 0 else p S * Real.log (p S / q S)) =
        (∑ S : Finset (Fin n), -eta (p S)) -
        ∑ S : Finset (Fin n), if p S = 0 then 0 else p S * Real.log (q S) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun S _ => ?_
      by_cases h0 : p S = 0
      · rw [if_pos h0, if_pos h0, h0, eta_zero]; ring
      · rw [if_neg h0, if_neg h0]
        have hppos : 0 < p S := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        rw [Real.log_div hppos.ne' (habs S h0).ne']
        unfold eta; ring
    rw [hsplit, sum_neg_distrib]
    have hq_log : ∑ S : Finset (Fin n), (if p S = 0 then 0 else p S * Real.log (q S)) =
        -∑ i : Fin n, binEntropy (a i) := by
      have hpt : ∀ S : Finset (Fin n),
          (if p S = 0 then 0 else p S * Real.log (q S)) =
          ∑ i : Fin n,
            (if i ∈ S then (if a i = 0 then 0 else p S * Real.log (a i))
             else (if 1 - a i = 0 then 0 else p S * Real.log (1 - a i))) := by
        intro S
        by_cases h0 : p S = 0
        · rw [if_pos h0]
          refine (sum_eq_zero fun i _ => ?_).symm
          split_ifs <;> simp [h0]
        · rw [if_neg h0]
          have hqpos := habs S h0
          have hlog_prod : Real.log (q S) =
              ∑ i : Fin n, Real.log (if i ∈ S then a i else 1 - a i) := by
            dsimp [q]
            refine Real.log_prod fun i _ => ?_
            by_cases hi : i ∈ S
            · rw [if_pos hi]
              have hppos : 0 < p S := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
              have hle := single_le_sum (f := fun T => if i ∈ T then p T else 0)
                (fun T _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (mem_univ S)
              rw [if_pos hi] at hle; rw [ha_eq i]; linarith
            · rw [if_neg hi]
              have hppos : 0 < p S := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
              have hle := single_le_sum (f := fun T => if i ∉ T then p T else 0)
                (fun T _ => by dsimp only [p]; split_ifs <;> positivity) (mem_univ S)
              rw [if_pos hi] at hle; rw [h1ma_eq i]; linarith
          rw [hlog_prod, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ S
          · have hai_pos : 0 < a i := by
              have hppos : 0 < p S := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
              have hle := single_le_sum (f := fun T => if i ∈ T then p T else 0)
                (fun T _ => by dsimp only [p]; split_ifs <;> positivity) (mem_univ S)
              rw [if_pos hi] at hle; rw [ha_eq i]; linarith
            simp [hi, hai_pos.ne']
          · have h1m_pos : 0 < 1 - a i := by
              have hppos : 0 < p S := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
              have hle := single_le_sum (f := fun T => if i ∉ T then p T else 0)
                (fun T _ => by dsimp only [p]; split_ifs <;> positivity) (mem_univ S)
              rw [if_pos hi] at hle; rw [h1ma_eq i]; linarith
            simp [hi, h1m_pos.ne']
      simp_rw [hpt]
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hterm : ∑ S : Finset (Fin n),
          (if i ∈ S then (if a i = 0 then 0 else p S * Real.log (a i))
           else (if 1 - a i = 0 then 0 else p S * Real.log (1 - a i))) =
          (if a i = 0 then 0 else a i * Real.log (a i)) +
          (if 1 - a i = 0 then 0 else (1 - a i) * Real.log (1 - a i)) := by
        have hsp : ∀ S : Finset (Fin n),
            (if i ∈ S then (if a i = 0 then 0 else p S * Real.log (a i))
             else (if 1 - a i = 0 then 0 else p S * Real.log (1 - a i))) =
            (if a i = 0 then 0 else (if i ∈ S then p S else 0) * Real.log (a i)) +
            (if 1 - a i = 0 then 0 else (if i ∉ S then p S else 0) * Real.log (1 - a i)) := by
          intro S; by_cases hi : i ∈ S <;> split_ifs <;> ring
        simp_rw [hsp, sum_add_distrib]
        congr 1
        · split_ifs
          · simp
          · rw [← sum_mul, ← ha_eq i]
        · split_ifs
          · simp
          · rw [← sum_mul, ← h1ma_eq i]
      rw [hterm]
      unfold binEntropy eta
      split_ifs with h1 h2
      · simp_all
      · simp_all
      · simp_all
      · ring
    rw [hq_log]; ring
  linarith

/-- Evaluation of an `𝔽₂`-polynomial given by its ANF monomial set `P : Finset (Finset (Fin n))`:
    `anfEval P x = ∑_{M ∈ P} ∏_{i ∈ M} x_i (mod 2)`. -/
def anfEval {n : ℕ} (P : Finset (Finset (Fin n))) (x : Cube n) : ZMod 2 :=
  ∑ M ∈ P, if ∀ i ∈ M, x i = true then (1 : ZMod 2) else 0

/-- Boolean `{±1}` function `f(x) = (-1)^{P(x)}` associated to ANF `P`. -/
def anfSign {n : ℕ} (P : Finset (Finset (Fin n))) (x : Cube n) : ℝ :=
  if anfEval P x = 0 then 1 else -1

lemma isBoolean_anfSign {n : ℕ} (P : Finset (Finset (Fin n))) : IsBoolean (anfSign P) := by
  intro x; unfold anfSign; split_ifs <;> simp

/-- `𝔽₂`-derivative of ANF `P` with respect to coordinate `i`:
    `∂_i P = {M \ {i} | M ∈ P, i ∈ M}`. -/
def anfDeriv {n : ℕ} (i : Fin n) (P : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (P.filter (fun M => i ∈ M)).image (fun M => M.erase i)

/-- Per-coordinate maximum ANF degree `D_i(P) = max ({0} ∪ {|M| : M ∈ P, i ∈ M})`. -/
def coordAnfDeg {n : ℕ} (i : Fin n) (P : Finset (Finset (Fin n))) : ℕ :=
  (P.filter (fun M => i ∈ M)).sup Finset.card

lemma anfEval_flipCoord_add {n : ℕ} (P : Finset (Finset (Fin n))) (x : Cube n) (i : Fin n) :
    anfEval P x + anfEval P (flipCoord x i) = anfEval (anfDeriv i P) x := by
  unfold anfEval anfDeriv
  rw [← sum_add_distrib]
  have hsplit : ∀ M : Finset (Fin n),
      (if ∀ j ∈ M, x j = true then (1 : ZMod 2) else 0) +
      (if ∀ j ∈ M, flipCoord x i j = true then (1 : ZMod 2) else 0) =
      if i ∈ M then (if ∀ j ∈ M.erase i, x j = true then (1 : ZMod 2) else 0) else 0 := by
    intro M
    by_cases hi : i ∈ M
    · rw [if_pos hi]
      by_cases hrest : ∀ j ∈ M.erase i, x j = true
      · rw [if_pos hrest]
        cases hxi : x i
        · have h1 : ¬ ∀ j ∈ M, x j = true := fun h => by have := h i hi; simp [hxi] at this
          have h2 : ∀ j ∈ M, flipCoord x i j = true := by
            intro j hj
            by_cases hji : j = i
            · subst hji; simp [flipCoord, hxi]
            · simp [flipCoord, hji, hrest j (mem_erase.mpr ⟨hji, hj⟩)]
          rw [if_neg h1, if_pos h2]; decide
        · have h1 : ∀ j ∈ M, x j = true := by
            intro j hj
            by_cases hji : j = i
            · subst hji; exact hxi
            · exact hrest j (mem_erase.mpr ⟨hji, hj⟩)
          have h2 : ¬ ∀ j ∈ M, flipCoord x i j = true := fun h => by
            have := h i hi; simp [flipCoord, hxi] at this
          rw [if_pos h1, if_neg h2]; decide
      · rw [if_neg hrest]
        push Not at hrest
        rcases hrest with ⟨j, hj, hjf⟩
        have hji : j ≠ i := (mem_erase.mp hj).1
        have hjM : j ∈ M := (mem_erase.mp hj).2
        have h1 : ¬ ∀ k ∈ M, x k = true := fun h => hjf (h j hjM)
        have h2 : ¬ ∀ k ∈ M, flipCoord x i k = true := fun h => by
          have := h j hjM; simp [flipCoord, hji] at this; exact hjf this
        simp [h1, h2]
    · rw [if_neg hi]
      have heq : (∀ j ∈ M, flipCoord x i j = true) ↔ (∀ j ∈ M, x j = true) := by
        refine forall₂_congr fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [flipCoord, hji]
      simp_rw [heq]
      by_cases h : ∀ j ∈ M, x j = true
      · rw [if_pos h]; decide
      · rw [if_neg h]; decide
  simp_rw [hsplit]
  rw [← sum_filter]
  refine (Finset.sum_image (f := fun M => if ∀ j ∈ M, x j = true then (1 : ZMod 2) else 0)
    (fun M₁ hM₁ M₂ hM₂ heq => ?_)).symm
  have hi1 : i ∈ M₁ := (mem_filter.mp hM₁).2
  have hi2 : i ∈ M₂ := (mem_filter.mp hM₂).2
  rw [← insert_erase hi1, ← insert_erase hi2, heq]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma influence_anfSign {n : ℕ} (P : Finset (Finset (Fin n))) (i : Fin n) :
    influence i (anfSign P) = expect (fun x => if anfEval (anfDeriv i P) x = 1 then (1 : ℝ) else 0) := by
  unfold influence
  refine expect_congr fun x => ?_
  unfold GrossLSICut.deriv anfSign
  have hadd := anfEval_flipCoord_add P x i
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one (anfEval P x) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (anfEval P (flipCoord x i)) with hb | hb <;>
    rw [ha, hb] at hadd <;> rw [ha, hb, ← hadd]
  · simp [h01]
  · simp; try norm_num
  · simp; try norm_num
  · rw [h11]; simp [h01]

/-- **10-Line `𝔽₂` Schwartz–Zippel Lemma (Zero Dimension Casts)**:
    Every nonempty ANF `P : Finset (Finset (Fin n))` of degree `≤ d` evaluates to `1` on
    at least a `2^{-d}` fraction of `Cube n`. -/
theorem f2_anf_schwartz_zippel {n : ℕ} :
    ∀ (d : ℕ) (P : Finset (Finset (Fin n))),
      P.Nonempty → (∀ M ∈ P, M.card ≤ d) →
      (1 / 2 : ℝ) ^ d ≤ expect (fun x => if anfEval P x = 1 then (1 : ℝ) else 0)
  | 0, P, hne, hdeg => by
      have hP : P = {∅} := by
        ext M; simp only [mem_singleton]
        constructor
        · intro hM; exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdeg M hM))
        · rintro rfl
          rcases hne with ⟨M₀, hM₀⟩
          have : M₀ = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdeg M₀ hM₀))
          exact this ▸ hM₀
      subst hP
      have h1 : ∀ x : Cube n, anfEval ({∅} : Finset (Finset (Fin n))) x = 1 := fun x => by
        rw [anfEval, sum_singleton]; simp
      simp_rw [h1]; simp [expect_const]
  | d + 1, P, hne, hdeg => by
      by_cases hex : ∃ M ∈ P, M.Nonempty
      · rcases hex with ⟨M₀, hM₀, ⟨i, hiM₀⟩⟩
        let P₁ := anfDeriv i P
        have hP₁_ne : P₁.Nonempty :=
          ⟨M₀.erase i, mem_image.mpr ⟨M₀, mem_filter.mpr ⟨hM₀, hiM₀⟩, rfl⟩⟩
        have hP₁_deg : ∀ M ∈ P₁, M.card ≤ d := by
          intro M hM
          rcases mem_image.mp hM with ⟨M', hM', rfl⟩
          have hM'P := (mem_filter.mp hM').1
          have hiM' := (mem_filter.mp hM').2
          have hle := hdeg M' hM'P
          rw [card_erase_of_mem hiM']; omega
        have ih := f2_anf_schwartz_zippel d P₁ hP₁_ne hP₁_deg
        have hpt : ∀ x : Cube n,
            (if anfEval P₁ x = 1 then (1 : ℝ) else 0) ≤
              (if anfEval P x = 1 then (1 : ℝ) else 0) +
              (if anfEval P (flipCoord x i) = 1 then (1 : ℝ) else 0) := by
          intro x
          have hadd := anfEval_flipCoord_add P x i
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h01 : (0 : ZMod 2) ≠ 1 := by decide
          rcases zmod2_eq_zero_or_one (anfEval P x) with ha | ha <;>
            rcases zmod2_eq_zero_or_one (anfEval P (flipCoord x i)) with hb | hb <;>
            rw [ha, hb] at hadd <;> dsimp [P₁] <;> rw [← hadd, ha, hb]
          · simp [h01]
          · simp [h01]
          · simp [h01]
          · rw [h11]; simp [h01]
        have hexp := expect_mono hpt
        rw [expect_add, expect_flipCoord i (fun x => if anfEval P x = 1 then (1 : ℝ) else 0)] at hexp
        rw [pow_succ']
        linarith
      · push Not at hex
        have hdeg0 : ∀ M ∈ P, M.card ≤ 0 := fun M hM => by
          rw [hex M hM]; simp
        have h0 := f2_anf_schwartz_zippel 0 P hne hdeg0
        have hpow : (1 / 2 : ℝ) ^ (d + 1) ≤ (1 / 2 : ℝ) ^ 0 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le _)
        exact hpow.trans h0

/-- **Mixed-Degree `𝔽₂`-Polynomial FEI (`fei-xhigh-parity` Theorem 6B-0, exact mixed form)**:
    For every `𝔽₂`-polynomial `P` (`f = (-1)^P`),
    `H(f) ≤ ∑_{i : D_i(P) ≥ 2} 2^{D_i(P) - 1} h_e(2^{-(D_i(P) - 1)}) I_i(f)`. -/
theorem f2_poly_fei_mixed {n : ℕ} (P : Finset (Finset (Fin n))) :
    fourierEntropy (anfSign P) ≤
      ∑ i ∈ univ.filter (fun i : Fin n => 2 ≤ coordAnfDeg i P),
        (2 : ℝ) ^ (coordAnfDeg i P - 1) *
          binEntropy ((1 / 2 : ℝ) ^ (coordAnfDeg i P - 1)) * influence i (anfSign P) := by
  refine (fourierEntropy_le_sum_binEntropy (isBoolean_anfSign P)).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  set di := coordAnfDeg i P
  by_cases hdi2 : 2 ≤ di
  · rw [if_pos hdi2]
    have hfilt_ne : (P.filter (fun M => i ∈ M)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : di = 0 := by dsimp [di, coordAnfDeg]; rw [hempty]; simp
      omega
    have hP₁_ne : (anfDeriv i P).Nonempty := hfilt_ne.image _
    have hP₁_deg : ∀ M ∈ anfDeriv i P, M.card ≤ di - 1 := by
      intro M hM
      rcases mem_image.mp hM with ⟨M', hM', rfl⟩
      have hle : M'.card ≤ di := Finset.le_sup (f := Finset.card) hM'
      have hiM' : i ∈ M' := (mem_filter.mp hM').2
      rw [card_erase_of_mem hiM']; omega
    have hsz : (1 / 2 : ℝ) ^ (di - 1) ≤ influence i (anfSign P) := by
      rw [influence_anfSign]; exact f2_anf_schwartz_zippel (di - 1) (anfDeriv i P) hP₁_ne hP₁_deg
    have hI_le1 : influence i (anfSign P) ≤ 1 := by
      rw [influence_anfSign]
      calc expect (fun x => if anfEval (anfDeriv i P) x = 1 then (1 : ℝ) else 0)
          ≤ expect (fun _ : Cube n => (1 : ℝ)) := expect_mono fun _ => by split_ifs <;> norm_num
        _ = 1 := expect_const 1
    have ha_pos : 0 < (1 / 2 : ℝ) ^ (di - 1) := by positivity
    have hI_pos : 0 < influence i (anfSign P) := lt_of_lt_of_le ha_pos hsz
    have hanti := binEntropy_div_antitone ha_pos hsz hI_le1
    have hmul := mul_le_mul_of_nonneg_right hanti hI_pos.le
    rw [div_mul_cancel₀ _ hI_pos.ne'] at hmul
    have hinv : binEntropy ((1 / 2 : ℝ) ^ (di - 1)) / (1 / 2 : ℝ) ^ (di - 1) =
        (2 : ℝ) ^ (di - 1) * binEntropy ((1 / 2 : ℝ) ^ (di - 1)) := by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
    rw [hinv] at hmul
    exact hmul
  · rw [if_neg hdi2]
    have hcases : di = 0 ∨ di = 1 := by omega
    rcases hcases with h0 | h1
    · -- D_i(P) = 0 ⇒ i appears in no monomial ⇒ I_i = 0 ⇒ h_e(0) = 0
      have hempty : P.filter (fun M => i ∈ M) = ∅ := by
        ext M; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hMP hiM
        have hle : M.card ≤ 0 := h0 ▸ Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨hMP, hiM⟩)
        have hpos : 0 < M.card := card_pos.mpr ⟨i, hiM⟩
        omega
      have hI0 : influence i (anfSign P) = 0 := by
        rw [influence_anfSign]; unfold anfDeriv; rw [hempty]
        simp [anfEval, expect_const]
      rw [hI0, binEntropy_zero]
    · -- D_i(P) = 1 ⇒ anfDeriv i P = {∅} ⇒ I_i = 1 ⇒ h_e(1) = 0
      have hfilt_ne : (P.filter (fun M => i ∈ M)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : di = 0 := by dsimp [di, coordAnfDeg]; rw [hempty]; simp
        omega
      have hderiv_eq : anfDeriv i P = {∅} := by
        ext M; simp only [mem_singleton]
        constructor
        · intro hM
          rcases mem_image.mp hM with ⟨M', hM', rfl⟩
          have hle : M'.card ≤ 1 := h1 ▸ Finset.le_sup (f := Finset.card) hM'
          have hiM' : i ∈ M' := (mem_filter.mp hM').2
          rw [← card_eq_zero, card_erase_of_mem hiM']; omega
        · rintro rfl
          rcases hfilt_ne with ⟨M', hM'⟩
          have hle : M'.card ≤ 1 := h1 ▸ Finset.le_sup (f := Finset.card) hM'
          have hiM' : i ∈ M' := (mem_filter.mp hM').2
          have her : M'.erase i = ∅ := by rw [← card_eq_zero, card_erase_of_mem hiM']; omega
          exact mem_image.mpr ⟨M', hM', her⟩
      have hI1 : influence i (anfSign P) = 1 := by
        rw [influence_anfSign, hderiv_eq]
        have : ∀ x : Cube n, anfEval ({∅} : Finset (Finset (Fin n))) x = 1 := fun _ => by
          rw [anfEval, sum_singleton]; simp
        simp_rw [this]; simp [expect_const]
      rw [hI1, binEntropy_one]

/-- **Degree-`≤ w` `𝔽₂`-Polynomial FEI (`fei-xhigh-parity` Theorem 6B-0)**:
    For every `w ≥ 1` and every `𝔽₂`-polynomial `P` of degree `≤ w`:
    `H((-1)^P) ≤ ((w - 1) * log 2 + 1) * I((-1)^P)`. -/
theorem f2_poly_fei_deg {n w : ℕ} (hw : 1 ≤ w) (P : Finset (Finset (Fin n)))
    (hdeg : ∀ M ∈ P, M.card ≤ w) :
    fourierEntropy (anfSign P) ≤ (((w - 1 : ℕ) : ℝ) * Real.log 2 + 1) * totalInfluence (anfSign P) := by
  refine (f2_poly_fei_mixed P).trans ?_
  unfold totalInfluence
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hdi2 : 2 ≤ coordAnfDeg i P
  · rw [if_pos hdi2]
    have hdi_le : coordAnfDeg i P ≤ w := Finset.sup_le fun M hM => hdeg M (mem_filter.mp hM).1
    have hcoeff : (2 : ℝ) ^ (coordAnfDeg i P - 1) * binEntropy ((1 / 2 : ℝ) ^ (coordAnfDeg i P - 1)) ≤
        ((w - 1 : ℕ) : ℝ) * Real.log 2 + 1 := by
      have ha_pos : 0 < (1 / 2 : ℝ) ^ (coordAnfDeg i P - 1) := by positivity
      have ha_le1 : (1 / 2 : ℝ) ^ (coordAnfDeg i P - 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hb := binEntropy_le_mul_log_add_one ha_pos ha_le1
      have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (coordAnfDeg i P - 1))
      have hcancel : (2 : ℝ) ^ (coordAnfDeg i P - 1) * ((1 / 2 : ℝ) ^ (coordAnfDeg i P - 1) *
          (Real.log (1 / (1 / 2 : ℝ) ^ (coordAnfDeg i P - 1)) + 1)) =
          ((coordAnfDeg i P - 1 : ℕ) : ℝ) * Real.log 2 + 1 := by
        have h1 : (2 : ℝ) ^ (coordAnfDeg i P - 1) * (1 / 2 : ℝ) ^ (coordAnfDeg i P - 1) = 1 := by
          rw [← mul_pow]; norm_num
        have h2 : 1 / (1 / 2 : ℝ) ^ (coordAnfDeg i P - 1) = (2 : ℝ) ^ (coordAnfDeg i P - 1) := by
          rw [one_div, one_div, inv_pow, inv_inv]
        rw [← mul_assoc, h1, one_mul, h2, Real.log_pow]
      rw [hcancel] at hmul
      have hcast : ((coordAnfDeg i P - 1 : ℕ) : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : coordAnfDeg i P - 1 ≤ w - 1)
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (influence_nonneg _ _)
  · rw [if_neg hdi2]
    exact mul_nonneg (by positivity) (influence_nonneg _ _)

/-- **Sharp `𝔽₂`-Quadratic FEI (`Theorem 6B-0` at `w = 2`)**:
    For EVERY `𝔽₂`-quadratic `P`, `H((-1)^P) ≤ (2 * log 2) * I((-1)^P)` (exact sharp constant!). -/
theorem f2_quadratic_fei {n : ℕ} (P : Finset (Finset (Fin n))) (hdeg : ∀ M ∈ P, M.card ≤ 2) :
    fourierEntropy (anfSign P) ≤ (2 * Real.log 2) * totalInfluence (anfSign P) := by
  refine (f2_poly_fei_mixed P).trans ?_
  unfold totalInfluence
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hdi2 : 2 ≤ coordAnfDeg i P
  · rw [if_pos hdi2]
    have hdi_le : coordAnfDeg i P ≤ 2 := Finset.sup_le fun M hM => hdeg M (mem_filter.mp hM).1
    have hdi_eq : coordAnfDeg i P = 2 := by omega
    rw [hdi_eq]
    have hval : (2 : ℝ) ^ (2 - 1) * binEntropy ((1 / 2 : ℝ) ^ (2 - 1)) = 2 * Real.log 2 := by
      unfold binEntropy eta
      norm_num
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
    rw [hval]
  · rw [if_neg hdi2]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (influence_nonneg _ _)

/-- **Sharp-Region `𝔽₂`-Cubic FEI (`Theorem 6B-0` at `w = 3`)**:
    For EVERY `𝔽₂`-cubic `P`, `H((-1)^P) ≤ (8 * log 2 - 3 * log 3) * I((-1)^P)` (`< 2.25 I`). -/
theorem f2_cubic_fei {n : ℕ} (P : Finset (Finset (Fin n))) (hdeg : ∀ M ∈ P, M.card ≤ 3) :
    fourierEntropy (anfSign P) ≤ (8 * Real.log 2 - 3 * Real.log 3) * totalInfluence (anfSign P) := by
  refine (f2_poly_fei_mixed P).trans ?_
  unfold totalInfluence
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hconst_pos : 0 ≤ 8 * Real.log 2 - 3 * Real.log 3 := by
    have hlog2 : Real.log 2 > 0 := Real.log_pos (by norm_num)
    have h1 : Real.log (2 ^ 8 : ℝ) - Real.log (3 ^ 3 : ℝ) = 8 * Real.log 2 - 3 * Real.log 3 := by
      rw [Real.log_pow, Real.log_pow]; norm_num
    rw [← h1]
    have hle : Real.log (3 ^ 3 : ℝ) ≤ Real.log (2 ^ 8 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith
  by_cases hdi2 : 2 ≤ coordAnfDeg i P
  · rw [if_pos hdi2]
    have hdi_le : coordAnfDeg i P ≤ 3 := Finset.sup_le fun M hM => hdeg M (mem_filter.mp hM).1
    have hcases : coordAnfDeg i P = 2 ∨ coordAnfDeg i P = 3 := by omega
    rcases hcases with h2 | h3
    · rw [h2]
      have hval2 : (2 : ℝ) ^ (2 - 1) * binEntropy ((1 / 2 : ℝ) ^ (2 - 1)) = 2 * Real.log 2 := by
        unfold binEntropy eta; norm_num
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
      rw [hval2]
      have hle : 2 * Real.log 2 ≤ 8 * Real.log 2 - 3 * Real.log 3 := by
        have h1 : Real.log (3 ^ 3 : ℝ) ≤ Real.log (2 ^ 6 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow, Real.log_pow] at h1; norm_num at h1; linarith
      exact mul_le_mul_of_nonneg_right hle (influence_nonneg _ _)
    · rw [h3]
      have hval3 : (2 : ℝ) ^ (3 - 1) * binEntropy ((1 / 2 : ℝ) ^ (3 - 1)) = 8 * Real.log 2 - 3 * Real.log 3 := by
        unfold binEntropy eta
        norm_num
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one,
          Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        norm_num; ring
      rw [hval3]
  · rw [if_neg hdi2]
    exact mul_nonneg hconst_pos (influence_nonneg _ _)

/-! ## Part II: Uniform `((5/2) ⌈log₂(4w)⌉ + 17) I(f)` FEI for Width-`≤ w` Signed DNFs/CNFs
     and `min(C₀(f), C₁(f)) ≤ w` (`fei-xhigh-cuts` Theorem R5-1) -/

/-- Binary decision tree on `Cube n`. -/
inductive DTree (n : ℕ) where
  | leaf (v : ℝ)
  | branch (i : Fin n) (lo hi : DTree n)

/-- Evaluate a decision tree on `x : Cube n`. -/
def DTree.eval {n : ℕ} : DTree n → Cube n → ℝ
  | .leaf v, _ => v
  | .branch i lo hi, x => if x i then hi.eval x else lo.eval x

/-- On-path query depth of `x : Cube n` in decision tree `T`. -/
def DTree.depth {n : ℕ} : DTree n → Cube n → ℕ
  | .leaf _, _ => 0
  | .branch i lo hi, x => 1 + if x i then hi.depth x else lo.depth x

/-- A decision tree is valid relative to a set `fixed` of already-queried coordinates if every
    leaf value is in `{±1}` and no path queries any coordinate in `fixed` or repeats a query. -/
def DTree.Valid {n : ℕ} (fixed : Finset (Fin n)) : DTree n → Prop
  | .leaf v => v = 1 ∨ v = -1
  | .branch i lo hi => i ∉ fixed ∧ lo.Valid (insert i fixed) ∧ hi.Valid (insert i fixed)

lemma DTree.Valid.isBoolean {n : ℕ} {fixed : Finset (Fin n)} {T : DTree n}
    (hT : T.Valid fixed) : IsBoolean T.eval := by
  induction T generalizing fixed with
  | leaf v => intro _; exact hT
  | branch i lo hi ihlo ihhi =>
      intro x
      dsimp [DTree.eval]
      cases x i
      · exact ihlo hT.2.1 x
      · exact ihhi hT.2.2 x

lemma DTree.eval_update_of_mem {n : ℕ} {fixed : Finset (Fin n)} {T : DTree n}
    (hT : T.Valid fixed) {i : Fin n} (hi : i ∈ fixed) (b : Bool) (x : Cube n) :
    T.eval (Function.update x i b) = T.eval x := by
  induction T generalizing fixed with
  | leaf v => rfl
  | branch j lo hi' ihlo ihhi =>
      have hji : j ≠ i := fun h => hT.1 (h ▸ hi)
      dsimp [DTree.eval]
      rw [Function.update_of_ne hji]
      cases x j
      · exact ihlo hT.2.1 (mem_insert_of_mem hi)
      · exact ihhi hT.2.2 (mem_insert_of_mem hi)

lemma DTree.depth_update_of_mem {n : ℕ} {fixed : Finset (Fin n)} {T : DTree n}
    (hT : T.Valid fixed) {i : Fin n} (hi : i ∈ fixed) (b : Bool) (x : Cube n) :
    T.depth (Function.update x i b) = T.depth x := by
  induction T generalizing fixed with
  | leaf v => rfl
  | branch j lo hi' ihlo ihhi =>
      have hji : j ≠ i := fun h => hT.1 (h ▸ hi)
      dsimp [DTree.depth]
      rw [Function.update_of_ne hji]
      cases x j
      · simp [ihlo hT.2.1 (mem_insert_of_mem hi)]
      · simp [ihhi hT.2.2 (mem_insert_of_mem hi)]

/-- If `f : Cube (n + 1) → ℝ` does not depend on coordinate `i`, then `H(restrictBit i b f) = H(f)`. -/
lemma fourierEntropy_restrictBit_of_indep {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (f : Cube (n + 1) → ℝ) (hindep : ∀ x c, f (Function.update x i c) = f x) :
    fourierEntropy (restrictBit i b f) = fourierEntropy f := by
  have hsame : restrictBit i false f = restrictBit i true f := by
    ext x; unfold restrictBit
    have hupd : Fin.insertNth (α := fun _ => Bool) i false x =
        Function.update (Fin.insertNth (α := fun _ => Bool) i true x) i false := by
      ext j
      refine Fin.succAboveCases i (by simp) (fun k => by
        simp [Fin.succAbove_ne, Function.update_of_ne]) j
    rw [hupd, hindep]
  have hcoeff_mem : ∀ S : Finset (Fin n), fourierCoeff f (insert i (liftSet i S)) = 0 := by
    intro S
    rw [fourierCoeff_insert_liftSet_eq_half_diff, hsame, sub_self, zero_div]
  have hcoeff_not : ∀ S : Finset (Fin n),
      fourierCoeff f (liftSet i S) = fourierCoeff (restrictBit i b f) S := by
    intro S
    rw [fourierCoeff_liftSet_eq_avg, hsame]
    cases b
    · rw [hsame]; ring
    · ring
  unfold fourierEntropy
  rw [sum_finset_split i]
  refine (sum_congr rfl fun S _ => ?_).symm
  rw [hcoeff_mem S, hcoeff_not S]; simp [eta]

/-- **Sharpened On-Path Decision-Tree Entropy Bound (Sharpened `Lemma R5-1.1`)**:
    For every valid decision tree `T` on `Cube n`:
    `H(T.eval) ≤ (6 + 4 log 2 + 4 / e) * 𝔼_x[1_{T(x) = -1} · depth_T(x)]` (`< 10.25 · 𝔼[...]`). -/
theorem dtree_entropy_le_negDepth {n : ℕ} {fixed : Finset (Fin n)} {T : DTree n}
    (hT : T.Valid fixed) :
    fourierEntropy T.eval ≤
      (6 + 4 * Real.log 2 + 4 / Real.exp 1) *
        expect (fun x => ((1 - T.eval x) / 2) * (T.depth x : ℝ)) := by
  induction T generalizing fixed with
  | leaf v =>
      have hH0 : fourierEntropy (DTree.leaf v : DTree n).eval = 0 := fourierEntropy_const hT
      have hD0 : expect (fun x : Cube n => ((1 - (DTree.leaf v : DTree n).eval x) / 2) *
          ((DTree.leaf v : DTree n).depth x : ℝ)) = 0 := by
        simp [DTree.depth, expect_const]
      rw [hH0, hD0, mul_zero]
  | branch i lo hi ihlo ihhi =>
      cases n with
      | zero => exact i.elim0
      | succ m =>
          set C₁ := 6 + 4 * Real.log 2 + 4 / Real.exp 1
          have hdec := entropyDecrement_le_const_mul_negProb i hT.isBoolean
          unfold entropyDecrement at hdec
          have hlo_eq : restrictBit i false (DTree.branch i lo hi).eval = restrictBit i false lo.eval := by
            ext x; simp [restrictBit, DTree.eval]
          have hhi_eq : restrictBit i true (DTree.branch i lo hi).eval = restrictBit i true hi.eval := by
            ext x; simp [restrictBit, DTree.eval]
          have hHlo : fourierEntropy (restrictBit i false (DTree.branch i lo hi).eval) =
              fourierEntropy lo.eval := by
            rw [hlo_eq]
            exact fourierEntropy_restrictBit_of_indep i false lo.eval
              (fun x c => lo.eval_update_of_mem hT.2.1 (mem_insert_self i fixed) c x)
          have hHhi : fourierEntropy (restrictBit i true (DTree.branch i lo hi).eval) =
              fourierEntropy hi.eval := by
            rw [hhi_eq]
            exact fourierEntropy_restrictBit_of_indep i true hi.eval
              (fun x c => hi.eval_update_of_mem hT.2.2 (mem_insert_self i fixed) c x)
          rw [hHlo, hHhi] at hdec
          -- Split expected on-path depth at the root query `i`
          have hdepth_split :
              expect (fun x : Cube (m + 1) =>
                ((1 - (DTree.branch i lo hi).eval x) / 2) * ((DTree.branch i lo hi).depth x : ℝ)) =
              ((1 - expect (DTree.branch i lo hi).eval) / 2) +
                (expect (fun x => ((1 - lo.eval x) / 2) * (lo.depth x : ℝ)) +
                 expect (fun x => ((1 - hi.eval x) / 2) * (hi.depth x : ℝ))) / 2 := by
            have hpt : ∀ x : Cube (m + 1),
                ((1 - (DTree.branch i lo hi).eval x) / 2) * ((DTree.branch i lo hi).depth x : ℝ) =
                ((1 - (DTree.branch i lo hi).eval x) / 2) +
                ((1 - (DTree.branch i lo hi).eval x) / 2) *
                  ((if x i then hi.depth x else lo.depth x : ℕ) : ℝ) := by
              intro x; dsimp [DTree.depth]; push_cast; ring
            rw [expect_congr hpt, expect_add]
            congr 1
            · rw [expect_div_const, expect_sub, expect_const]
            · rw [expect_split i (fun x => ((1 - (DTree.branch i lo hi).eval x) / 2) *
                ((if x i then hi.depth x else lo.depth x : ℕ) : ℝ))]
              congr 1; congr 1
              · have h1 : restrictBit i false (fun x => ((1 - (DTree.branch i lo hi).eval x) / 2) *
                    ((if x i then hi.depth x else lo.depth x : ℕ) : ℝ)) =
                    restrictBit i false (fun x => ((1 - lo.eval x) / 2) * (lo.depth x : ℝ)) := by
                  ext x; simp [restrictBit, DTree.eval]
                have h2 : restrictBit i false (fun x => ((1 - lo.eval x) / 2) * (lo.depth x : ℝ)) =
                    restrictBit i true (fun x => ((1 - lo.eval x) / 2) * (lo.depth x : ℝ)) := by
                  ext x; unfold restrictBit
                  have hupd : Fin.insertNth (α := fun _ => Bool) i false x =
                      Function.update (Fin.insertNth (α := fun _ => Bool) i true x) i false := by
                    ext j; refine Fin.succAboveCases i (by simp)
                      (fun k => by simp [Fin.succAbove_ne, Function.update_of_ne]) j
                  dsimp only
                  rw [hupd, lo.eval_update_of_mem hT.2.1 (mem_insert_self i fixed),
                    lo.depth_update_of_mem hT.2.1 (mem_insert_self i fixed)]
                have hs := expect_split i (fun x => ((1 - lo.eval x) / 2) * (lo.depth x : ℝ))
                rw [h2] at hs
                rw [h1, h2]; linarith
              · have h1 : restrictBit i true (fun x => ((1 - (DTree.branch i lo hi).eval x) / 2) *
                    ((if x i then hi.depth x else lo.depth x : ℕ) : ℝ)) =
                    restrictBit i true (fun x => ((1 - hi.eval x) / 2) * (hi.depth x : ℝ)) := by
                  ext x; simp [restrictBit, DTree.eval]
                have h2 : restrictBit i false (fun x => ((1 - hi.eval x) / 2) * (hi.depth x : ℝ)) =
                    restrictBit i true (fun x => ((1 - hi.eval x) / 2) * (hi.depth x : ℝ)) := by
                  ext x; unfold restrictBit
                  have hupd : Fin.insertNth (α := fun _ => Bool) i false x =
                      Function.update (Fin.insertNth (α := fun _ => Bool) i true x) i false := by
                    ext j; refine Fin.succAboveCases i (by simp)
                      (fun k => by simp [Fin.succAbove_ne, Function.update_of_ne]) j
                  dsimp only
                  rw [hupd, hi.eval_update_of_mem hT.2.2 (mem_insert_self i fixed),
                    hi.depth_update_of_mem hT.2.2 (mem_insert_self i fixed)]
                have hs := expect_split i (fun x => ((1 - hi.eval x) / 2) * (hi.depth x : ℝ))
                rw [h2] at hs
                rw [h1]; linarith
          have hlo := ihlo hT.2.1
          have hhi := ihhi hT.2.2
          rw [hdepth_split]
          linarith

/-! ### Signed Clauses, DNFs, and Canonical Decision Tree (`CDT`) -/

/-- A signed conjunction clause `⋀_{i ∈ vars} (x_i = val i)` on `Cube n`. -/
structure SignedClause (n : ℕ) where
  vars : Finset (Fin n)
  val : Fin n → Bool

/-- Clause satisfaction at full assignment `x : Cube n`. -/
def SignedClause.holds {n : ℕ} (c : SignedClause n) (x : Cube n) : Bool :=
  decide (∀ i ∈ c.vars, x i = c.val i)

/-- Whether clause `c` is already falsified by fixing coordinates outside `F` to `z`. -/
def SignedClause.falsified {n : ℕ} (c : SignedClause n) (F : Finset (Fin n)) (z : Cube n) : Bool :=
  decide (∃ i ∈ c.vars, i ∉ F ∧ z i ≠ c.val i)

/-- Signed DNF evaluation in `{±1}`: `+1` iff some clause in `C` holds, `-1` iff all are falsified. -/
def dnfEval {n : ℕ} (C : List (SignedClause n)) (x : Cube n) : ℝ :=
  if ∃ c ∈ C, c.holds x = true then 1 else -1

lemma isBoolean_dnfEval {n : ℕ} (C : List (SignedClause n)) : IsBoolean (dnfEval C) := by
  intro x; unfold dnfEval; split_ifs <;> simp

/-- Query all variables in a list `vs`, updating partial assignment `z` along branches and calling
    continuation `k` at the leaves. -/
def queryList {n : ℕ} : List (Fin n) → (Cube n → DTree n) → Cube n → DTree n
  | [], k, z => k z
  | v :: vs, k, z =>
      .branch v
        (queryList vs k (Function.update z v false))
        (queryList vs k (Function.update z v true))

lemma queryList_valid {n : ℕ} (vs : List (Fin n)) (hnodup : vs.Nodup)
    (fixed : Finset (Fin n)) (hdisj : ∀ v ∈ vs, v ∉ fixed)
    (k : Cube n → DTree n) (hk : ∀ z, (k z).Valid (fixed ∪ vs.toFinset)) (z : Cube n) :
    (queryList vs k z).Valid fixed := by
  induction vs generalizing fixed z with
  | nil => simpa [queryList] using hk z
  | cons v rest ih =>
      rw [List.nodup_cons] at hnodup
      refine ⟨hdisj v (by simp), ?_, ?_⟩
      · refine ih hnodup.2 (insert v fixed) (fun u hu => ?_) (fun z' => ?_) _
        · rw [mem_insert, not_or]; exact ⟨fun h => hnodup.1 (h ▸ hu), hdisj u (by simp [hu])⟩
        · have heq : insert v fixed ∪ rest.toFinset = fixed ∪ (v :: rest).toFinset := by
            ext u; simp
          rw [heq]; exact hk z'
      · refine ih hnodup.2 (insert v fixed) (fun u hu => ?_) (fun z' => ?_) _
        · rw [mem_insert, not_or]; exact ⟨fun h => hnodup.1 (h ▸ hu), hdisj u (by simp [hu])⟩
        · have heq : insert v fixed ∪ rest.toFinset = fixed ∪ (v :: rest).toFinset := by
            ext u; simp
          rw [heq]; exact hk z'

lemma queryList_eval {n : ℕ} (vs : List (Fin n)) (k : Cube n → DTree n) (z x : Cube n) :
    (queryList vs k z).eval x = (k (fun i => if i ∈ vs then x i else z i)).eval x := by
  induction vs generalizing z with
  | nil => simp [queryList]
  | cons v rest ih =>
      dsimp [queryList, DTree.eval]
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        have harg : (fun i => if i ∈ rest then x i else Function.update z v false i) =
            (fun i => if i ∈ v :: rest then x i else z i) := by
          ext i; by_cases hr : i ∈ rest
          · simp [hr]
          · by_cases hiv : i = v
            · subst hiv; simp [hr, hxv]
            · simp [hr, hiv]
        rw [harg]
      · simp only [↓reduceIte]
        rw [ih]
        have harg : (fun i => if i ∈ rest then x i else Function.update z v true i) =
            (fun i => if i ∈ v :: rest then x i else z i) := by
          ext i; by_cases hr : i ∈ rest
          · simp [hr]
          · by_cases hiv : i = v
            · subst hiv; simp [hr, hxv]
            · simp [hr, hiv]
        rw [harg]

lemma queryList_depth {n : ℕ} (vs : List (Fin n)) (k : Cube n → DTree n) (z x : Cube n) :
    (queryList vs k z).depth x = vs.length + (k (fun i => if i ∈ vs then x i else z i)).depth x := by
  induction vs generalizing z with
  | nil => simp [queryList]
  | cons v rest ih =>
      dsimp [queryList, DTree.depth]
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        have harg : (fun i => if i ∈ rest then x i else Function.update z v false i) =
            (fun i => if i ∈ v :: rest then x i else z i) := by
          ext i; by_cases hr : i ∈ rest
          · simp [hr]
          · by_cases hiv : i = v
            · subst hiv; simp [hr, hxv]
            · simp [hr, hiv]
        rw [harg]; omega
      · simp only [↓reduceIte]
        rw [ih]
        have harg : (fun i => if i ∈ rest then x i else Function.update z v true i) =
            (fun i => if i ∈ v :: rest then x i else z i) := by
          ext i; by_cases hr : i ∈ rest
          · simp [hr]
          · by_cases hiv : i = v
            · subst hiv; simp [hr, hxv]
            · simp [hr, hiv]
        rw [harg]; omega

private lemma card_sdiff_inter_lt {n : ℕ} {A F : Finset (Fin n)} (h : (A ∩ F).Nonempty) :
    (F \ (A ∩ F)).card < F.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨sdiff_subset, fun heq => ?_⟩
  rcases h with ⟨v, hv⟩
  have h1 : v ∈ F \ (A ∩ F) := by rw [heq]; exact (mem_inter.mp hv).2
  exact (mem_sdiff.mp h1).2 hv

private lemma disjoint_foldr_union {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (s : Finset β) (L : List α) (h : ∀ a ∈ L, Disjoint s (f a)) :
    Disjoint s (L.foldr (fun a acc => f a ∪ acc) ∅) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldr_cons, disjoint_union_right]
      exact ⟨h hd (by simp), ih (fun a ha => h a (by simp [ha]))⟩

private lemma sum_fin_lt_eq_list_map_sum {α : Type*} (L : List α) (g : α → ℝ)
    {n : ℕ} (hlen : L.length ≤ n) :
    ∑ a : Fin (n + 1), (if ha : a.val < L.length then g (L[a.val]'ha) else 0) =
      (L.map g).sum := by
  have h1 : ∑ a : Fin (n + 1), (if ha : a.val < L.length then g (L[a.val]'ha) else 0) =
      ∑ a ∈ (univ : Finset (Fin (n + 1))).filter (fun a => a.val < L.length),
        if ha : a.val < L.length then g (L[a.val]'ha) else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ => by split_ifs <;> rfl
  rw [h1]
  have h2 : ∑ b : Fin L.length, g (L[b.val]'b.isLt) = (L.map g).sum := by
    have hmap : List.ofFn (fun b : Fin L.length => g (L[b.val]'b.isLt)) = L.map g := by
      apply List.ext_getElem <;> simp
    rw [← hmap, List.sum_ofFn]
  rw [← h2]
  refine Finset.sum_bij (fun a ha => ⟨a.val, (mem_filter.mp ha).2⟩)
    (fun _ _ => mem_univ _)
    (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) h))
    (fun b _ => ⟨⟨b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, by ext; rfl⟩)
    (fun a ha => by rw [dif_pos (mem_filter.mp ha).2])

/-- Canonical decision tree `CDT(C|_{z_{Fᶜ}})` built by strong recursion on `F.card`:
    repeatedly pick the first clause not falsified outside `F` and query all its free variables. -/
noncomputable def cdt {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n)) (z : Cube n) : DTree n :=
  match C.find? (fun c => !c.falsified F z) with
  | none => .leaf (-1)
  | some c =>
      if (c.vars ∩ F).Nonempty then
        queryList (c.vars ∩ F).toList (fun z' => cdt C (F \ (c.vars ∩ F)) z') z
      else
        .leaf 1
termination_by F.card
decreasing_by exact card_sdiff_inter_lt ‹_›

/-- Stage trace of `CDT(C|_{x_{Fᶜ}})` along `x`: list of `(c_a, V_a)` queried along `x`. -/
noncomputable def cdtStages {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n)) (x : Cube n) :
    List (SignedClause n × Finset (Fin n)) :=
  match C.find? (fun c => !c.falsified F x) with
  | none => []
  | some c =>
      if (c.vars ∩ F).Nonempty then
        (c, c.vars ∩ F) :: cdtStages C (F \ (c.vars ∩ F)) x
      else
        []
termination_by F.card
decreasing_by exact card_sdiff_inter_lt ‹_›

lemma cdt_valid {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n)) (z : Cube n) :
    (cdt C F z).Valid Fᶜ := by
  induction hn : F.card using Nat.strong_induction_on generalizing F z with
  | _ m ih =>
      unfold cdt
      cases hfind : C.find? (fun c => !c.falsified F z) with
      | none => exact Or.inr rfl
      | some c =>
          dsimp only
          split_ifs with hV
          · refine queryList_valid (c.vars ∩ F).toList (Finset.nodup_toList _) Fᶜ
              (fun v hv => by rw [mem_compl, not_not]; exact (mem_inter.mp (mem_toList.mp hv)).2)
              _ (fun z' => ?_) z
            have hlt : (F \ (c.vars ∩ F)).card < m := by
              rw [← hn]; exact card_sdiff_inter_lt hV
            have hcompl : Fᶜ ∪ (c.vars ∩ F).toList.toFinset = (F \ (c.vars ∩ F))ᶜ := by
              ext u; simp [mem_compl, mem_sdiff]; tauto
            rw [hcompl]
            exact ih _ hlt (F \ (c.vars ∩ F)) z' rfl
          · exact Or.inl rfl

lemma cdt_eval {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n)) (z x : Cube n) :
    (cdt C F z).eval x = restrictSubcube (dnfEval C) F z x := by
  induction hn : F.card using Nat.strong_induction_on generalizing F z with
  | _ m ih =>
      unfold cdt
      cases hfind : C.find? (fun c => !c.falsified F z) with
      | none =>
          dsimp [DTree.eval, restrictSubcube, dnfEval]
          have hno : ¬ ∃ c ∈ C, c.holds (fun i => if i ∈ F then x i else z i) = true := by
            rintro ⟨c, hcC, hch⟩
            have hnf : c.falsified F z = true := by
              have := List.find?_eq_none.mp hfind c hcC
              cases h : c.falsified F z <;> simp_all
            simp only [SignedClause.falsified, decide_eq_true_eq] at hnf
            rcases hnf with ⟨i, hiV, hiF, hzi⟩
            simp only [SignedClause.holds, decide_eq_true_eq] at hch
            have := hch i hiV; simp [hiF] at this; exact hzi this
          rw [if_neg hno]
      | some c =>
          dsimp only
          split_ifs with hV
          · rw [queryList_eval]
            have hlt : (F \ (c.vars ∩ F)).card < m := by
              rw [← hn]; exact card_sdiff_inter_lt hV
            rw [ih _ hlt (F \ (c.vars ∩ F)) _ rfl]
            unfold restrictSubcube; congr 1; ext i
            by_cases hiF : i ∈ F
            · by_cases hiV : i ∈ c.vars <;> simp [hiF, hiV]
            · simp [hiF]
          · dsimp [DTree.eval, restrictSubcube, dnfEval]
            have hmem : c ∈ C := List.mem_of_find?_eq_some hfind
            have hnf : c.falsified F z = false := by
              have := List.find?_some hfind; simpa using this
            have hch : c.holds (fun i => if i ∈ F then x i else z i) = true := by
              simp only [SignedClause.holds, decide_eq_true_eq]
              intro i hi
              have hiF : i ∉ F := fun h => hV ⟨i, mem_inter.mpr ⟨hi, h⟩⟩
              simp only [hiF, ↓reduceIte]
              by_contra hne
              have hfals : c.falsified F z = true := by
                simp only [SignedClause.falsified, decide_eq_true_eq]
                exact ⟨i, hi, hiF, hne⟩
              rw [hfals] at hnf; cases hnf
            rw [if_pos ⟨c, hmem, hch⟩]

/-- `cdt C F z` depends on `z` only outside `F`. -/
lemma cdt_congr_compl {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n))
    {z₁ z₂ : Cube n} (h : ∀ i ∉ F, z₁ i = z₂ i) :
    cdt C F z₁ = cdt C F z₂ := by
  induction hn : F.card using Nat.strong_induction_on generalizing F z₁ z₂ with
  | _ m ih =>
      unfold cdt
      have hfals_eq : ∀ c : SignedClause n, c.falsified F z₁ = c.falsified F z₂ := by
        intro c; unfold SignedClause.falsified
        simp only [decide_eq_decide]
        exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun hiF => by rw [h i hiF]
      have hfind_eq : C.find? (fun c => !c.falsified F z₁) = C.find? (fun c => !c.falsified F z₂) := by
        congr 1; ext c; rw [hfals_eq c]
      rw [hfind_eq]
      cases hfind : C.find? (fun c => !c.falsified F z₂) with
      | none => rfl
      | some c =>
          dsimp only
          split_ifs with hV
          · have hlt : (F \ (c.vars ∩ F)).card < m := by
              rw [← hn]; exact card_sdiff_inter_lt hV
            have hq : ∀ (vs : List (Fin n)) (u₁ u₂ : Cube n),
                (∀ i ∉ F, u₁ i = u₂ i) →
                (∀ i ∈ c.vars ∩ F, i ∉ vs → u₁ i = u₂ i) →
                queryList vs (fun z' => cdt C (F \ (c.vars ∩ F)) z') u₁ =
                queryList vs (fun z' => cdt C (F \ (c.vars ∩ F)) z') u₂ := by
              intro vs
              induction vs with
              | nil =>
                  intro u₁ u₂ huF huV
                  exact ih _ hlt (F \ (c.vars ∩ F)) (fun i hi => by
                    by_cases hiF : i ∈ F
                    · exact huV i (by simp only [mem_sdiff, hiF, true_and, not_not] at hi; exact hi) (by simp)
                    · exact huF i hiF) rfl
              | cons v rest ihr =>
                  intro u₁ u₂ huF huV
                  dsimp [queryList]
                  congr 1
                  · exact ihr _ _ (fun i hiF => by
                      by_cases hiv : i = v
                      · subst hiv; simp
                      · simp [hiv, huF i hiF])
                      (fun i hiV hirest => by
                        by_cases hiv : i = v
                        · subst hiv; simp
                        · simp [hiv, huV i hiV (by simp [hiv, hirest])])
                  · exact ihr _ _ (fun i hiF => by
                      by_cases hiv : i = v
                      · subst hiv; simp
                      · simp [hiv, huF i hiF])
                      (fun i hiV hirest => by
                        by_cases hiv : i = v
                        · subst hiv; simp
                        · simp [hiv, huV i hiV (by simp [hiv, hirest])])
            exact hq (c.vars ∩ F).toList z₁ z₂ h (fun i hi hnot => absurd (mem_toList.mpr hi) hnot)
          · rfl

/-- Along `x`, `(cdt C F x).depth x` equals the sum of `V_a.card` over `cdtStages C F x`. -/
lemma cdt_depth_eq_stages_sum {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n)) (x : Cube n) :
    (cdt C F x).depth x = ((cdtStages C F x).map (fun p => p.2.card)).sum := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ m ih =>
      unfold cdt cdtStages
      cases hfind : C.find? (fun c => !c.falsified F x) with
      | none => rfl
      | some c =>
          dsimp only
          split_ifs with hV
          · rw [queryList_depth]
            have harg : (fun i => if i ∈ (c.vars ∩ F).toList then x i else x i) = x := by
              ext i; simp
            rw [harg, Finset.length_toList]
            have hlt : (F \ (c.vars ∩ F)).card < m := by
              rw [← hn]; exact card_sdiff_inter_lt hV
            rw [ih _ hlt (F \ (c.vars ∩ F)) rfl]
            simp
          · rfl

/-- Key invariant of `cdtStages C F x`:
    1. Every stage `(c_a, V_a)` has `c_a ∈ C`, `V_a ⊆ F`, `V_a = c_a.vars ∩ F_a` nonempty.
    2. The sets `V_a` are pairwise disjoint. -/
lemma cdtStages_subset_and_disjoint {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n))
    (x : Cube n) :
    (∀ p ∈ cdtStages C F x, p.1 ∈ C ∧ p.2 ⊆ F ∧ p.2 ⊆ p.1.vars ∧ p.2.Nonempty) ∧
    (cdtStages C F x).Pairwise (fun p q => Disjoint p.2 q.2) := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ m ih =>
      unfold cdtStages
      cases hfind : C.find? (fun c => !c.falsified F x) with
      | none => simp
      | some c =>
          dsimp only
          split_ifs with hV
          · have hlt : (F \ (c.vars ∩ F)).card < m := by
              rw [← hn]; exact card_sdiff_inter_lt hV
            have hrec := ih _ hlt (F \ (c.vars ∩ F)) rfl
            constructor
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | htail
              · exact ⟨List.mem_of_find?_eq_some hfind, inter_subset_right, inter_subset_left, hV⟩
              · have ht := hrec.1 p htail
                exact ⟨ht.1, ht.2.1.trans sdiff_subset, ht.2.2.1, ht.2.2.2⟩
            · rw [List.pairwise_cons]
              refine ⟨fun q hq => ?_, hrec.2⟩
              exact Finset.disjoint_of_subset_right (hrec.1 q hq).2.1 disjoint_sdiff_self_right
          · simp

/-- Flip a set `U` of coordinates of `x : Cube n`. -/
def flipSet {n : ℕ} (x : Cube n) (U : Finset (Fin n)) : Cube n :=
  fun i => if i ∈ U then !x i else x i

lemma flipSet_flipSet {n : ℕ} (x : Cube n) (U : Finset (Fin n)) :
    flipSet (flipSet x U) U = x := by
  ext i; unfold flipSet; by_cases hi : i ∈ U <;> simp [hi]

lemma flipSet_insert {n : ℕ} (x : Cube n) {v : Fin n} {W : Finset (Fin n)} (hv : v ∉ W) :
    flipSet x (insert v W) = flipCoord (flipSet x W) v := by
  ext i; unfold flipSet flipCoord
  by_cases hiv : i = v
  · subst hiv; simp [hv]
  · by_cases hiW : i ∈ W <;> simp [hiv, hiW]

/-- Every stage `(c_a, V_a)` of `cdtStages C F x` when `dnfEval C x = -1` has a nonempty
    falsified subset `S_a = {v ∈ V_a | x v ≠ c_a.val v}`, and flipping `S_a` satisfies `c_a`. -/
lemma cdtStages_falsified_set {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n))
    (x : Cube n) (hx : dnfEval C x = -1) :
    ∀ p ∈ cdtStages C F x,
      (p.2.filter (fun v => x v ≠ p.1.val v)).Nonempty ∧
      p.1.holds (flipSet x (p.2.filter (fun v => x v ≠ p.1.val v))) = true := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ m ih =>
      unfold cdtStages
      cases hfind : C.find? (fun c => !c.falsified F x) with
      | none => simp
      | some c =>
          dsimp only
          split_ifs with hV
          · have hlt : (F \ (c.vars ∩ F)).card < m := by
              rw [← hn]; exact card_sdiff_inter_lt hV
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htail
            · have hmem : c ∈ C := List.mem_of_find?_eq_some hfind
              have hnf : c.falsified F x = false := by
                have := List.find?_some hfind; simpa using this
              have hch_false : c.holds x = false := by
                by_contra htrue
                have h1 : c.holds x = true := by cases h : c.holds x <;> simp_all
                have : dnfEval C x = 1 := by unfold dnfEval; rw [if_pos ⟨c, hmem, h1⟩]
                linarith
              constructor
              · simp only [SignedClause.holds, decide_eq_false_iff_not, not_forall] at hch_false
                rcases hch_false with ⟨v, hvV, hxv⟩
                have hvF : v ∈ F := by
                  by_contra hvnot
                  have hfals : c.falsified F x = true := by
                    simp only [SignedClause.falsified, decide_eq_true_eq]
                    exact ⟨v, hvV, hvnot, hxv⟩
                  rw [hfals] at hnf; cases hnf
                exact ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hvV, hvF⟩, hxv⟩⟩
              · simp only [SignedClause.holds, decide_eq_true_eq]
                intro i hi
                unfold flipSet
                by_cases hxi : x i = c.val i
                · have hnot : i ∉ (c.vars ∩ F).filter (fun v => x v ≠ c.val v) := by simp [hxi]
                  rw [if_neg hnot]; exact hxi
                · have hiF : i ∈ F := by
                    by_contra hinot
                    have hfals : c.falsified F x = true := by
                      simp only [SignedClause.falsified, decide_eq_true_eq]
                      exact ⟨i, hi, hinot, hxi⟩
                    rw [hfals] at hnf; cases hnf
                  have hmemS : i ∈ (c.vars ∩ F).filter (fun v => x v ≠ c.val v) :=
                    mem_filter.mpr ⟨mem_inter.mpr ⟨hi, hiF⟩, hxi⟩
                  rw [if_pos hmemS]
                  cases hx' : x i <;> cases hc' : c.val i <;> simp_all
            · exact ih _ hlt (F \ (c.vars ∩ F)) rfl p htail
          · simp

/-- **Prefix Preservation Lemma (Shared Core of Injections `Φ₂` and `Φ₃`)**:
    Suppose `cdtStages C F x` has length `> a`, with `a`-th stage `(c_a, V_a)` and earlier queried
    variable union `V_{<a}`. If `(x̃, F̃)` satisfies `F̃ ⊆ F`, `x̃` agrees with `x` on `Fᶜ ∪ V_{<a}`,
    `V_{<a} ⊆ F̃`, and `c_a` is neither falsified nor fully satisfied outside `F̃ \ V_{<a}` at `x̃`,
    then `cdtStages C F̃ x̃` ALSO has length `> a`, with the EXACT same `a`-th clause `c_a`! -/
lemma cdtStages_prefix_preserved {n : ℕ} (C : List (SignedClause n)) :
    ∀ (a : ℕ) (F Ftilde : Finset (Fin n)) (x xtilde : Cube n)
      (ha : a < (cdtStages C F x).length),
      let c_a := ((cdtStages C F x)[a]'ha).1
      Ftilde ⊆ F →
      (∀ i ∉ F, xtilde i = x i) →
      (∀ b (hb : b < a),
        let V_b := ((cdtStages C F x)[b]'(lt_trans hb ha)).2
        V_b ⊆ Ftilde ∧ ∀ i ∈ V_b, xtilde i = x i) →
      (c_a.falsified (Ftilde \ (Finset.univ.biUnion fun b : Fin a =>
          ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2)) xtilde = false) →
      ((c_a.vars ∩ (Ftilde \ (Finset.univ.biUnion fun b : Fin a =>
          ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2))).Nonempty) →
      ∃ (ha' : a < (cdtStages C Ftilde xtilde).length),
        ((cdtStages C Ftilde xtilde)[a]'ha').1 = c_a ∧
        ((cdtStages C Ftilde xtilde)[a]'ha').2 =
          c_a.vars ∩ (Ftilde \ (Finset.univ.biUnion fun b : Fin a =>
            ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2)) := by
  intro a
  induction a with
  | zero =>
      intro F Ftilde x xtilde ha c_a hsub hx_out _ hnf hne
      have hbi : (Finset.univ.biUnion fun b : Fin 0 =>
          ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2) = ∅ := by simp
      rw [hbi, sdiff_empty] at hnf hne
      -- Unfold cdtStages C F x at step 0 to recover the first non-falsified clause c_a
      have hfind_F : C.find? (fun c => !c.falsified F x) = some c_a := by
        dsimp [c_a]
        generalize hlen : cdtStages C F x = L at ha ⊢
        unfold cdtStages at hlen
        cases hf : C.find? (fun c => !c.falsified F x) with
        | none => rw [hf] at hlen; subst hlen; simp at ha
        | some c =>
            rw [hf] at hlen; dsimp only at hlen
            split_ifs at hlen with hV
            · subst hlen; rfl
            · subst hlen; simp at ha
      -- Any clause preceding c_a in C was falsified under (F, x), hence STILL falsified under (Ftilde, xtilde)!
      have hfind_Ft : C.find? (fun c => !c.falsified Ftilde xtilde) = some c_a := by
        -- Prove via helper on arbitrary list prefix
        have hgen : ∀ (L : List (SignedClause n)),
            L.find? (fun c => !c.falsified F x) = some c_a →
            L.find? (fun c => !c.falsified Ftilde xtilde) = some c_a := by
          intro L
          induction L with
          | nil => intro h; simp at h
          | cons d ds ihL =>
              intro h
              simp only [List.find?_cons] at h ⊢
              cases hdF : !d.falsified F x
              · rw [hdF] at h
                -- d is falsified under (F, x), so it is still falsified under (Ftilde, xtilde)
                have hd_true : d.falsified F x = true := by simpa using hdF
                simp only [SignedClause.falsified, decide_eq_true_eq] at hd_true
                rcases hd_true with ⟨i, hiV, hiF, hxi⟩
                have hiFt : i ∉ Ftilde := fun h1 => hiF (hsub h1)
                have hd_ft : d.falsified Ftilde xtilde = true := by
                  simp only [SignedClause.falsified, decide_eq_true_eq]
                  exact ⟨i, hiV, hiFt, by rw [hx_out i hiF]; exact hxi⟩
                simp [hd_ft, ihL h]
              · rw [hdF] at h
                have hdeq : d = c_a := Option.some.inj h
                subst hdeq
                simp [hnf]
        exact hgen C hfind_F
      have hstep : cdtStages C Ftilde xtilde =
          (c_a, c_a.vars ∩ Ftilde) :: cdtStages C (Ftilde \ (c_a.vars ∩ Ftilde)) xtilde := by
        conv_lhs => unfold cdtStages
        rw [hfind_Ft]; dsimp only; rw [if_pos hne]
      have ha' : 0 < (cdtStages C Ftilde xtilde).length := by rw [hstep]; simp
      refine ⟨ha', ?_, ?_⟩
      · simp [hstep]
      · simp [hstep]
  | succ a ih =>
      intro F Ftilde x xtilde ha c_a hsub hx_out hprev hnf hne
      -- Unfold step 0 of cdtStages C F x
      have h0lt : 0 < (cdtStages C F x).length := lt_trans (Nat.zero_lt_succ a) ha
      -- Extract step-0 clause c₀ and V₀ = c₀.vars ∩ F
      have hstep0 : ∃ c₀, C.find? (fun c => !c.falsified F x) = some c₀ ∧
          (c₀.vars ∩ F).Nonempty ∧
          cdtStages C F x = (c₀, c₀.vars ∩ F) :: cdtStages C (F \ (c₀.vars ∩ F)) x := by
        generalize hlen : cdtStages C F x = L at h0lt
        unfold cdtStages at hlen
        cases hf : C.find? (fun c => !c.falsified F x) with
        | none => rw [hf] at hlen; subst hlen; simp at h0lt
        | some c₀ =>
            rw [hf] at hlen; dsimp only at hlen
            split_ifs at hlen with hV₀
            · exact ⟨c₀, rfl, hV₀, hlen.symm⟩
            · subst hlen; simp at h0lt
      rcases hstep0 with ⟨c₀, hfind0, hV₀_ne, hL_eq⟩
      set V₀ := c₀.vars ∩ F
      -- From hprev at b = 0: V₀ ⊆ Ftilde and xtilde agrees with x on V₀!
      have hprev0 := hprev 0 (Nat.zero_lt_succ a)
      have hV₀_eq0 : ((cdtStages C F x)[0]'h0lt).2 = V₀ := by simp [hL_eq, V₀]
      rw [hV₀_eq0] at hprev0
      -- Therefore c₀ is not falsified under (Ftilde, xtilde) and c₀.vars ∩ Ftilde = V₀!
      have hc₀_nf_F : c₀.falsified F x = false := by
        have := List.find?_some hfind0; simpa using this
      have hc₀_nf_Ft : c₀.falsified Ftilde xtilde = false := by
        by_contra htrue
        have ht : c₀.falsified Ftilde xtilde = true := by cases h : c₀.falsified Ftilde xtilde <;> simp_all
        simp only [SignedClause.falsified, decide_eq_true_eq] at ht
        rcases ht with ⟨i, hiV, hiFt, hxi⟩
        have hiF : i ∉ F := fun h1 => hiFt (hprev0.1 (mem_inter.mpr ⟨hiV, h1⟩))
        have hfF : c₀.falsified F x = true := by
          simp only [SignedClause.falsified, decide_eq_true_eq]
          exact ⟨i, hiV, hiF, by rw [← hx_out i hiF]; exact hxi⟩
        rw [hfF] at hc₀_nf_F; cases hc₀_nf_F
      have hV₀_inter_Ft : c₀.vars ∩ Ftilde = V₀ := by
        ext i; simp only [mem_inter, V₀]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hprev0.1 (mem_inter.mpr ⟨h1, h2⟩)⟩⟩
      -- So step 0 of cdtStages C Ftilde xtilde ALSO picks c₀ and queries V₀!
      have hfind0_Ft : C.find? (fun c => !c.falsified Ftilde xtilde) = some c₀ := by
        have hgen : ∀ (L : List (SignedClause n)),
            L.find? (fun c => !c.falsified F x) = some c₀ →
            L.find? (fun c => !c.falsified Ftilde xtilde) = some c₀ := by
          intro L; induction L with
          | nil => intro h; simp at h
          | cons d ds ihL =>
              intro h; simp only [List.find?_cons] at h ⊢
              cases hdF : !d.falsified F x
              · rw [hdF] at h
                have hd_true : d.falsified F x = true := by simpa using hdF
                simp only [SignedClause.falsified, decide_eq_true_eq] at hd_true
                rcases hd_true with ⟨i, hiV, hiF, hxi⟩
                have hd_ft : d.falsified Ftilde xtilde = true := by
                  simp only [SignedClause.falsified, decide_eq_true_eq]
                  exact ⟨i, hiV, fun h1 => hiF (hsub h1), by rw [hx_out i hiF]; exact hxi⟩
                simp [hd_ft, ihL h]
              · rw [hdF] at h; cases Option.some.inj h; simp [hc₀_nf_Ft]
        exact hgen C hfind0
      have hLt_eq : cdtStages C Ftilde xtilde =
          (c₀, V₀) :: cdtStages C (Ftilde \ V₀) xtilde := by
        conv_lhs => unfold cdtStages
        rw [hfind0_Ft]; dsimp only; rw [hV₀_inter_Ft, if_pos hV₀_ne]
      -- Now apply IH to F' = F \ V₀, Ftilde' = Ftilde \ V₀ at index a!
      have ha_tail : a < (cdtStages C (F \ V₀) x).length := by
        have := ha; rw [hL_eq, List.length_cons] at this; omega
      have hca_tail : ((cdtStages C (F \ V₀) x)[a]'ha_tail).1 = c_a := by
        dsimp [c_a]; simp [hL_eq]
      have hbi_eq : (Finset.univ.biUnion fun b : Fin (a + 1) =>
            ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2) =
          V₀ ∪ (Finset.univ.biUnion fun b : Fin a =>
            ((cdtStages C (F \ V₀) x)[b.val]'(lt_trans b.isLt ha_tail)).2) := by
        ext i; simp only [mem_biUnion, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨b, hb⟩
          refine Fin.cases ?_ (fun b' => ?_) b hb
          · intro hi; left; simpa [hL_eq, V₀] using hi
          · intro hi; right; exact ⟨b', by simpa [hL_eq] using hi⟩
        · rintro (hi | ⟨b', hi⟩)
          · exact ⟨0, by simpa [hL_eq, V₀] using hi⟩
          · exact ⟨b'.succ, by simpa [hL_eq] using hi⟩
      have hsdiff_eq : Ftilde \ (Finset.univ.biUnion fun b : Fin (a + 1) =>
            ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2) =
          (Ftilde \ V₀) \ (Finset.univ.biUnion fun b : Fin a =>
            ((cdtStages C (F \ V₀) x)[b.val]'(lt_trans b.isLt ha_tail)).2) := by
        rw [hbi_eq, sdiff_union_distrib]
        ext i; simp only [mem_inter, mem_sdiff]; tauto
      have hsub' : Ftilde \ V₀ ⊆ F \ V₀ := sdiff_subset_sdiff hsub Subset.rfl
      have hx_out' : ∀ i ∉ F \ V₀, xtilde i = x i := by
        intro i hi
        by_cases hiF : i ∈ F
        · have hiV₀ : i ∈ V₀ := by
            by_contra hnot; exact hi (mem_sdiff.mpr ⟨hiF, hnot⟩)
          exact hprev0.2 i hiV₀
        · exact hx_out i hiF
      have hprev' : ∀ b (hb : b < a),
          let V_b := ((cdtStages C (F \ V₀) x)[b]'(lt_trans hb ha_tail)).2
          V_b ⊆ Ftilde \ V₀ ∧ ∀ i ∈ V_b, xtilde i = x i := by
        intro b hb
        have hpb := hprev (b + 1) (Nat.succ_lt_succ hb)
        have hVb_eq : ((cdtStages C F x)[b + 1]'(lt_trans (Nat.succ_lt_succ hb) ha)).2 =
            ((cdtStages C (F \ V₀) x)[b]'(lt_trans hb ha_tail)).2 := by simp [hL_eq]
        rw [hVb_eq] at hpb
        have hdisj_V₀ : ((cdtStages C (F \ V₀) x)[b]'(lt_trans hb ha_tail)).2 ⊆ F \ V₀ :=
          ((cdtStages_subset_and_disjoint C (F \ V₀) x).1 _ (List.getElem_mem _)).2.1
        refine ⟨fun i hi => mem_sdiff.mpr ⟨hpb.1 hi, (mem_sdiff.mp (hdisj_V₀ hi)).2⟩, hpb.2⟩
      have hnf' : ((cdtStages C (F \ V₀) x)[a]'ha_tail).1.falsified
          ((Ftilde \ V₀) \ (Finset.univ.biUnion fun b : Fin a =>
            ((cdtStages C (F \ V₀) x)[b.val]'(lt_trans b.isLt ha_tail)).2)) xtilde = false := by
        rw [hca_tail, ← hsdiff_eq]; exact hnf
      have hne' : (((cdtStages C (F \ V₀) x)[a]'ha_tail).1.vars ∩
          ((Ftilde \ V₀) \ (Finset.univ.biUnion fun b : Fin a =>
            ((cdtStages C (F \ V₀) x)[b.val]'(lt_trans b.isLt ha_tail)).2))).Nonempty := by
        rw [hca_tail, ← hsdiff_eq]; exact hne
      obtain ⟨ha'_tail, hca'_tail, hVa'_tail⟩ :=
        ih (F \ V₀) (Ftilde \ V₀) x xtilde ha_tail hsub' hx_out' hprev' hnf' hne'
      have ha' : a + 1 < (cdtStages C Ftilde xtilde).length := by
        rw [hLt_eq, List.length_cons]; omega
      refine ⟨ha', ?_, ?_⟩
      · simp only [hLt_eq, List.getElem_cons_succ]; rw [hca'_tail, hca_tail]
      · simp only [hLt_eq, List.getElem_cons_succ]; rw [hVa'_tail, hca_tail, ← hsdiff_eq]

/-- Helper: Bernoulli(`p`) subset weight summed over `F' ⊆ Uᶜ` gives `p^{|U|}` when multiplied by
    `p^{|U|}` (exact identity `∑_{F' ⊆ Uᶜ} probAlive p (F' ∪ U) = p^{|U|}`). -/
lemma sum_probAlive_union_disjoint {n : ℕ} (p : ℝ) (U : Finset (Fin n)) :
    ∑ F' ∈ Uᶜ.powerset, probAlive p (F' ∪ U) = p ^ U.card := by
  have h1 : ∀ F' ∈ Uᶜ.powerset,
      probAlive p (F' ∪ U) = p ^ U.card * (p ^ F'.card * (1 - p) ^ (Uᶜ.card - F'.card)) := by
    intro F' hF'
    have hdisj : Disjoint F' U := Finset.disjoint_left.mpr fun i hiF' hiU =>
      (mem_compl.mp (mem_powerset.mp hF' hiF')) hiU
    unfold probAlive
    rw [card_union_of_disjoint hdisj, pow_add]
    have hcard : n - (F'.card + U.card) = Uᶜ.card - F'.card := by
      have hadd := card_add_card_compl U; rw [Fintype.card_fin] at hadd; omega
    rw [hcard]; ring
  rw [sum_congr rfl h1, ← mul_sum]
  have hsum1 : ∑ F' ∈ Uᶜ.powerset, p ^ F'.card * (1 - p) ^ (Uᶜ.card - F'.card) = 1 := by
    have hl : ∏ _i ∈ Uᶜ, (p + (1 - p)) = (1 : ℝ) := prod_eq_one fun _ _ => by ring
    refine Eq.trans ?_ hl
    rw [Finset.prod_add]
    refine sum_congr rfl fun F' hF' => ?_
    rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hF')]
  rw [hsum1, mul_one]

/-- Helper: `∑_{W ⊆ A} p^{|W| + 1} = p * (1 + p)^{|A|}`. -/
lemma sum_pow_succ_powerset {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    ∑ W ∈ A.powerset, p ^ (W.card + 1) = p * (1 + p) ^ A.card := by
  have h := Finset.prod_add (s := A) (f := fun _ => p) (g := fun _ => (1 : ℝ))
  have hl : ∏ _i ∈ A, (p + 1) = (1 + p) ^ A.card := by
    rw [prod_const]; congr 1; ring
  rw [hl] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [prod_const, prod_const_one, mul_one, pow_succ']

/-- Expected count of `0`-side pivotal pairs `(x, v)` equals `(1 / 2) * I(f)`. -/
lemma expect_neg_pivotal_eq_half_totalInfluence {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    expect (fun x => ∑ v : Fin n, if f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * totalInfluence f := by
  rw [expect_sum]
  unfold totalInfluence
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hflip : expect (fun x => if f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) =
      expect (fun x => if f x = 1 ∧ f (flipCoord x v) = -1 then (1 : ℝ) else 0) := by
    rw [← expect_flipCoord v (fun x => if f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0)]
    refine expect_congr fun x => ?_
    rw [flipCoord_involutive]
    rcases hf x with h1 | h1 <;> rcases hf (flipCoord x v) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have hadd : expect (fun x => if f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) +
      expect (fun x => if f x = 1 ∧ f (flipCoord x v) = -1 then (1 : ℝ) else 0) =
      influence v f := by
    rw [← expect_add]; unfold influence
    refine expect_congr fun x => ?_
    unfold GrossLSICut.deriv
    rcases hf x with h1 | h1 <;> rcases hf (flipCoord x v) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  linarith

/-- **Injection `Φ₁` (Bounding Stage Count `r(x, F)`)**:
    For every width-`≤ w` signed DNF `C` (`w ≥ 1`) and `p ∈ [0, 1]`:
    `∑ F, probAlive p F * 𝔼_x[1_{f(x) = -1} · (cdtStages C F x).length] ≤ (1/2) p (1 + p)^{w - 1} I(f)`. -/
lemma cdt_stages_count_le {n w : ℕ} (hw : 1 ≤ w) (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - dnfEval C x) / 2) * ((cdtStages C F x).length : ℝ)) ≤
      (1 / 2 : ℝ) * p * (1 + p) ^ (w - 1) * totalInfluence (dnfEval C) := by
  let f := dnfEval C
  have hf : IsBoolean f := isBoolean_dnfEval C
  -- Define weighted stage index domain Σ (x, F), Fin (cdtStages C F x).length with f x = -1
  let Dom := {q : (Cube n × Finset (Fin n)) × Fin (n + 1) //
    f q.1.1 = -1 ∧ q.2.val < (cdtStages C q.1.2 q.1.1).length}
  -- Note every stage queries ≥ 1 distinct variable, so length ≤ n < n + 1!
  have hlen_le : ∀ (F : Finset (Fin n)) (x : Cube n), (cdtStages C F x).length ≤ n := by
    intro F x
    have h1 := cdtStages_subset_and_disjoint C F x
    have hsum : ((cdtStages C F x).map (fun p => p.2.card)).sum ≤ F.card := by
      have hgen : ∀ (L : List (SignedClause n × Finset (Fin n))),
          (∀ p ∈ L, p.2 ⊆ F) → L.Pairwise (fun p q => Disjoint p.2 q.2) →
          (L.map (fun p => p.2.card)).sum ≤
            (L.foldr (fun (p : SignedClause n × Finset (Fin n)) (acc : Finset (Fin n)) => p.2 ∪ acc) ∅).card ∧
          L.foldr (fun (p : SignedClause n × Finset (Fin n)) (acc : Finset (Fin n)) => p.2 ∪ acc) ∅ ⊆ F := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons hd tl ih =>
            intro hsub hpw
            rw [List.pairwise_cons] at hpw
            have ht := ih (fun q hq => hsub q (by simp [hq])) hpw.2
            have hdisj : Disjoint hd.2 (tl.foldr (fun p acc => p.2 ∪ acc) ∅) :=
              disjoint_foldr_union Prod.snd hd.2 tl hpw.1
            simp only [List.map_cons, List.sum_cons, List.foldr_cons]
            rw [card_union_of_disjoint hdisj]
            exact ⟨by omega, union_subset (hsub hd (by simp)) ht.2⟩
      have hr := hgen (cdtStages C F x) (fun p hp => (h1.1 p hp).2.1) h1.2
      exact hr.1.trans (card_le_card hr.2)
    have hge : (cdtStages C F x).length ≤ ((cdtStages C F x).map (fun p => p.2.card)).sum := by
      have hgen : ∀ (L : List (SignedClause n × Finset (Fin n))),
          (∀ p ∈ L, p.2.Nonempty) → L.length ≤ (L.map (fun p => p.2.card)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro hne; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have h1 : 1 ≤ hd.2.card := card_pos.mpr (hne hd (by simp))
            have h2 := ih (fun q hq => hne q (by simp [hq]))
            omega
      exact hgen (cdtStages C F x) (fun p hp => (h1.1 p hp).2.2.2)
    have hFn : F.card ≤ n := by simpa using card_le_univ F
    omega
  -- For each valid (x, F, a) with f x = -1, pick a minimum-cardinality U ⊆ S_a with f(x^U) = 1
  have hminU : ∀ (x : Cube n) (F : Finset (Fin n)) (a : ℕ)
      (hx : f x = -1) (ha : a < (cdtStages C F x).length),
      ∃ U : Finset (Fin n),
        U ⊆ ((cdtStages C F x)[a]'ha).2.filter (fun v => x v ≠ ((cdtStages C F x)[a]'ha).1.val v) ∧
        U.Nonempty ∧ f (flipSet x U) = 1 ∧
        ∀ U' : Finset (Fin n), U' ⊂ U → f (flipSet x U') = -1 := by
    intro x F a hx ha
    set p_a := (cdtStages C F x)[a]'ha
    set S_a := p_a.2.filter (fun v => x v ≠ p_a.1.val v)
    have hS_prop := cdtStages_falsified_set C F x hx p_a (List.getElem_mem ha)
    have hS_good : f (flipSet x S_a) = 1 := by
      unfold f dnfEval
      have hcC : p_a.1 ∈ C := ((cdtStages_subset_and_disjoint C F x).1 p_a (List.getElem_mem ha)).1
      rw [if_pos ⟨p_a.1, hcC, hS_prop.2⟩]
    let Good := S_a.powerset.filter (fun U => f (flipSet x U) = 1)
    have hGood_ne : Good.Nonempty := ⟨S_a, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hS_good⟩⟩
    obtain ⟨U, hUGood, hUmin⟩ := Finset.exists_min_image Good Finset.card hGood_ne
    have hUsub : U ⊆ S_a := mem_powerset.mp (mem_filter.mp hUGood).1
    have hUeval : f (flipSet x U) = 1 := (mem_filter.mp hUGood).2
    have hUne : U.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      have hflip0 : flipSet x ∅ = x := by ext i; simp [flipSet]
      rw [hflip0, hx] at hUeval; norm_num at hUeval
    refine ⟨U, hUsub, hUne, hUeval, fun U' hU'lt => ?_⟩
    rcases hf (flipSet x U') with h1 | h1
    · have hU'Good : U' ∈ Good := mem_filter.mpr ⟨mem_powerset.mpr (hU'lt.subset.trans hUsub), h1⟩
      have hle := hUmin U' hU'Good
      have hlt := Finset.card_lt_card hU'lt
      omega
    · exact h1
  -- Define Phi1 : Dom → (Cube n × Fin n) × (Finset (Fin n) × Finset (Fin n))
  -- mapping (x, F, a) ↦ ((x', v), (W, F')) where U = insert v W, x' = x^W, F' = F \ U
  let chooseU (q : Dom) : Finset (Fin n) :=
    Classical.choose (hminU q.1.1.1 q.1.1.2 q.1.2.val q.2.1 q.2.2)
  have hchooseU : ∀ q : Dom,
      let U := chooseU q
      let p_a := (cdtStages C q.1.1.2 q.1.1.1)[q.1.2.val]'q.2.2
      U ⊆ p_a.2.filter (fun v => q.1.1.1 v ≠ p_a.1.val v) ∧
      U.Nonempty ∧ f (flipSet q.1.1.1 U) = 1 ∧
      ∀ U' : Finset (Fin n), U' ⊂ U → f (flipSet q.1.1.1 U') = -1 :=
    fun q => Classical.choose_spec (hminU q.1.1.1 q.1.1.2 q.1.2.val q.2.1 q.2.2)
  let phi1 (q : Dom) : (Cube n × Fin n) × (Finset (Fin n) × Finset (Fin n)) :=
    let U := chooseU q
    let v := U.max' (hchooseU q).2.1
    let W := U.erase v
    ((flipSet q.1.1.1 W, v), (W, q.1.1.2 \ U))
  -- 1. Injectivity of phi1!
  have hphi1_inj : Function.Injective phi1 := by
    intro q₁ q₂ heq
    dsimp [phi1] at heq
    have hx' := (Prod.mk.inj (Prod.mk.inj heq).1).1
    have hv := (Prod.mk.inj (Prod.mk.inj heq).1).2
    have hW := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hF' := (Prod.mk.inj (Prod.mk.inj heq).2).2
    -- Recover U₁ = U₂ = insert v W
    set U₁ := chooseU q₁
    set U₂ := chooseU q₂
    have hv₁ : U₁.max' (hchooseU q₁).2.1 ∈ U₁ := max'_mem U₁ _
    have hv₂ : U₂.max' (hchooseU q₂).2.1 ∈ U₂ := max'_mem U₂ _
    have hUeq : U₁ = U₂ := by
      rw [← insert_erase hv₁, ← insert_erase hv₂, hW, hv]
    -- Recover x₁ = x₂
    have hxeq : q₁.1.1.1 = q₂.1.1.1 := by
      have := congrArg (fun y => flipSet y (U₁.erase (U₁.max' (hchooseU q₁).2.1))) hx'
      rw [flipSet_flipSet] at this
      rw [hW, flipSet_flipSet] at this
      exact this
    -- Recover F₁ = F₂ (since U₁ ⊆ V_a ⊆ F₁ and U₂ ⊆ V_b ⊆ F₂)
    have hU₁F₁ : U₁ ⊆ q₁.1.1.2 :=
      ((hchooseU q₁).1.trans (filter_subset _ _)).trans
        ((cdtStages_subset_and_disjoint C q₁.1.1.2 q₁.1.1.1).1 _ (List.getElem_mem q₁.2.2)).2.1
    have hU₂F₂ : U₂ ⊆ q₂.1.1.2 :=
      ((hchooseU q₂).1.trans (filter_subset _ _)).trans
        ((cdtStages_subset_and_disjoint C q₂.1.1.2 q₂.1.1.1).1 _ (List.getElem_mem q₂.2.2)).2.1
    have hFeq : q₁.1.1.2 = q₂.1.1.2 := by
      rw [← sdiff_union_of_subset hU₁F₁, ← sdiff_union_of_subset hU₂F₂, hF', hUeq]
    -- Recover a₁ = a₂ from pairwise disjointness of V_a and v ∈ V_{a₁} ∩ V_{a₂}!
    have haeq : q₁.1.2 = q₂.1.2 := by
      apply Fin.ext
      by_contra hne
      have hpw := (cdtStages_subset_and_disjoint C q₁.1.1.2 q₁.1.1.1).2
      have hget := List.pairwise_iff_getElem.mp hpw
      have hv_in1 : U₁.max' (hchooseU q₁).2.1 ∈ ((cdtStages C q₁.1.1.2 q₁.1.1.1)[q₁.1.2.val]'q₁.2.2).2 :=
        (filter_subset _ _) ((hchooseU q₁).1 hv₁)
      have hv_in2 : U₁.max' (hchooseU q₁).2.1 ∈ ((cdtStages C q₁.1.1.2 q₁.1.1.1)[q₂.1.2.val]'(hFeq ▸ hxeq ▸ q₂.2.2)).2 := by
        have h1 : U₂.max' (hchooseU q₂).2.1 ∈ ((cdtStages C q₂.1.1.2 q₂.1.1.1)[q₂.1.2.val]'q₂.2.2).2 :=
          (filter_subset _ _) ((hchooseU q₂).1 hv₂)
        rw [← hv] at h1
        have heq_l : cdtStages C q₂.1.1.2 q₂.1.1.1 = cdtStages C q₁.1.1.2 q₁.1.1.1 := by rw [hFeq, hxeq]
        simpa [heq_l] using h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.disjoint_left.mp (hget _ _ q₁.2.2 (hFeq ▸ hxeq ▸ q₂.2.2) hlt) hv_in1 hv_in2
      · exact Finset.disjoint_left.mp (hget _ _ (hFeq ▸ hxeq ▸ q₂.2.2) q₁.2.2 hgt) hv_in2 hv_in1
    apply Subtype.ext
    exact Prod.ext (Prod.ext hxeq hFeq) haeq
  -- 2. Characterize image of phi1 inside the codomain of pivotal (x', v) × W ⊆ T*(x'^v).vars.erase v × F' ⊆ (insert v W)ᶜ
  let firstSat (y : Cube n) : Finset (Fin n) :=
    match C.find? (fun c => c.holds y) with
    | some c => c.vars
    | none => ∅
  have hfirstSat_card : ∀ y : Cube n, (firstSat y).card ≤ w := by
    intro y; dsimp [firstSat]
    cases hf1 : C.find? (fun c => c.holds y) with
    | none => simp
    | some c => exact hwidth c (List.mem_of_find?_eq_some hf1)
  let Codom : Finset ((Cube n × Fin n) × (Finset (Fin n) × Finset (Fin n))) :=
    univ.filter fun r =>
      let x' := r.1.1
      let v := r.1.2
      let W := r.2.1
      let F' := r.2.2
      (f x' = -1 ∧ f (flipCoord x' v) = 1) ∧
      W ⊆ (firstSat (flipCoord x' v)).erase v ∧
      F' ⊆ (insert v W)ᶜ
  have hphi1_mem : ∀ q : Dom, phi1 q ∈ Codom := by
    intro q
    dsimp [Codom, phi1]
    set U := chooseU q
    set v := U.max' (hchooseU q).2.1
    set W := U.erase v
    have hvU : v ∈ U := max'_mem U _
    have hvW : v ∉ W := notMem_erase v U
    have hUeq : insert v W = U := insert_erase hvU
    have hflip_v : flipCoord (flipSet q.1.1.1 W) v = flipSet q.1.1.1 U := by
      rw [← hUeq, flipSet_insert _ hvW]
    have hW_ssub : W ⊂ U := erase_ssubset hvU
    have hfx' : f (flipSet q.1.1.1 W) = -1 := (hchooseU q).2.2.2 W hW_ssub
    have hfx'v : f (flipCoord (flipSet q.1.1.1 W) v) = 1 := by
      rw [hflip_v]; exact (hchooseU q).2.2.1
    -- Show W ⊆ (firstSat (x'^v)).erase v using minimality of U!
    have hW_sub : W ⊆ (firstSat (flipCoord (flipSet q.1.1.1 W) v)).erase v := by
      rw [hflip_v]
      have hex_sat : ∃ c ∈ C, c.holds (flipSet q.1.1.1 U) = true := by
        have h1 := (hchooseU q).2.2.1
        unfold f dnfEval at h1
        by_contra hno; rw [if_neg hno] at h1; norm_num at h1
      cases hfs : C.find? (fun c => c.holds (flipSet q.1.1.1 U)) with
      | none =>
          rcases hex_sat with ⟨c, hcC, hch⟩
          have := List.find?_eq_none.mp hfs c hcC
          simp [hch] at this
      | some cstar =>
          have hfs_eq : firstSat (flipSet q.1.1.1 U) = cstar.vars := by dsimp [firstSat]; rw [hfs]
          rw [hfs_eq]
          have hcstar_C : cstar ∈ C := List.mem_of_find?_eq_some hfs
          have hcstar_holds : cstar.holds (flipSet q.1.1.1 U) = true :=
            List.find?_some (p := fun (c : SignedClause n) => c.holds (flipSet q.1.1.1 U)) hfs
          -- Let Q := U ∩ cstar.vars; then cstar holds at flipSet x Q!
          have hQ_holds : cstar.holds (flipSet q.1.1.1 (U ∩ cstar.vars)) = true := by
            simp only [SignedClause.holds, decide_eq_true_eq] at hcstar_holds ⊢
            intro i hi
            have h1 := hcstar_holds i hi
            unfold flipSet at h1 ⊢
            by_cases hiU : i ∈ U <;> simp [hiU, hi] at h1 ⊢ <;> exact h1
          have hQ_eval : f (flipSet q.1.1.1 (U ∩ cstar.vars)) = 1 := by
            unfold f dnfEval; rw [if_pos ⟨cstar, hcstar_C, hQ_holds⟩]
          have hU_sub_cstar : U ⊆ cstar.vars := by
            by_contra hnot
            have hssub : U ∩ cstar.vars ⊂ U := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨inter_subset_left, fun heq => hnot ?_⟩
              intro i hi; exact (mem_inter.mp (heq ▸ hi)).2
            have hm := (hchooseU q).2.2.2 (U ∩ cstar.vars) hssub
            rw [hm] at hQ_eval; norm_num at hQ_eval
          exact erase_subset_erase v hU_sub_cstar
    have hF'_sub : q.1.1.2 \ U ⊆ (insert v W)ᶜ := by
      rw [hUeq]; intro i hi; rw [mem_compl]; exact (mem_sdiff.mp hi).2
    rw [mem_filter]
    exact ⟨mem_univ _, ⟨hfx', hfx'v⟩, hW_sub, hF'_sub⟩
  -- 3. Weight preservation: probAlive p F = probAlive p (F' ∪ insert v W)
  have hweight_eq : ∀ q : Dom,
      probAlive p q.1.1.2 = probAlive p ((phi1 q).2.2 ∪ insert (phi1 q).1.2 (phi1 q).2.1) := by
    intro q; dsimp [phi1]
    set U := chooseU q
    have hvU : U.max' (hchooseU q).2.1 ∈ U := max'_mem U _
    have hUF : U ⊆ q.1.1.2 :=
      ((hchooseU q).1.trans (filter_subset _ _)).trans
        ((cdtStages_subset_and_disjoint C q.1.1.2 q.1.1.1).1 _ (List.getElem_mem q.2.2)).2.1
    rw [insert_erase hvU, sdiff_union_of_subset hUF]
  -- 4. Rewrite LHS as sum over Dom, bound by sum over Codom via injection phi1!
  have hlhs_eq : ∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ)) =
      (∑ q : Dom, probAlive p q.1.1.2) / (2 : ℝ) ^ n := by
    unfold GrossLSICut.expect
    simp_rw [mul_div_assoc', ← sum_div]
    congr 1
    simp_rw [mul_sum]
    have hDom_sum : ∑ q : Dom, probAlive p q.1.1.2 =
        ∑ F : Finset (Fin n), ∑ x : Cube n,
          probAlive p F * (((1 - f x) / 2) * ((cdtStages C F x).length : ℝ)) := by
      rw [sum_comm]
      trans ∑ p1 : (Cube n × Finset (Fin n)) × Fin (n + 1),
          if f p1.1.1 = -1 ∧ p1.2.val < (cdtStages C p1.1.2 p1.1.1).length then probAlive p p1.1.2 else 0
      · rw [← sum_filter]
        exact (Finset.sum_subtype
          (univ.filter fun p1 : (Cube n × Finset (Fin n)) × Fin (n + 1) =>
            f p1.1.1 = -1 ∧ p1.2.val < (cdtStages C p1.1.2 p1.1.1).length)
          (fun _ => by simp) (fun p1 => probAlive p p1.1.2)).symm
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => sum_congr rfl fun F _ => ?_
        rcases hf x with hx1 | hx1
        · have hne : f x ≠ -1 := by rw [hx1]; norm_num
          have h0 : ∀ a : Fin (n + 1),
              (if f x = -1 ∧ a.val < (cdtStages C F x).length then probAlive p F else 0) = 0 :=
            fun a => if_neg (fun h => hne h.1)
          simp_rw [h0]; simp [hx1]
        · have hcond : ∀ a : Fin (n + 1),
              (f x = -1 ∧ a.val < (cdtStages C F x).length) ↔ a.val < (cdtStages C F x).length := by
            intro a; simp [hx1]
          simp_rw [hcond, ← sum_filter, sum_const, nsmul_eq_mul]
          have hcard : (univ.filter (fun a : Fin (n + 1) => a.val < (cdtStages C F x).length)).card =
              (cdtStages C F x).length := by
            have hle := hlen_le F x
            trans (Finset.range (cdtStages C F x).length).card
            · refine Finset.card_bij (fun a _ => a.val)
                (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
                (fun a₁ _ a₂ _ h => Fin.ext h)
                (fun k hk => ⟨⟨k, by have := mem_range.mp hk; omega⟩,
                  mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
            · exact card_range _
          rw [hcard, hx1]; ring
    rw [hDom_sum]
  have hinj_le : ∑ q : Dom, probAlive p q.1.1.2 ≤
      ∑ r ∈ Codom, probAlive p (r.2.2 ∪ insert r.1.2 r.2.1) := by
    calc
      ∑ q : Dom, probAlive p q.1.1.2
          = ∑ q : Dom, probAlive p ((phi1 q).2.2 ∪ insert (phi1 q).1.2 (phi1 q).2.1) :=
            sum_congr rfl fun q _ => hweight_eq q
      _ = ∑ r ∈ univ.image phi1, probAlive p (r.2.2 ∪ insert r.1.2 r.2.1) :=
            (Finset.sum_image (f := fun r : (Cube n × Fin n) × (Finset (Fin n) × Finset (Fin n)) =>
              probAlive p (r.2.2 ∪ insert r.1.2 r.2.1)) (fun q₁ _ q₂ _ h => hphi1_inj h)).symm
      _ ≤ ∑ r ∈ Codom, probAlive p (r.2.2 ∪ insert r.1.2 r.2.1) := by
            refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_)
              (fun r _ _ => probAlive_nonneg hp0 hp1 _)
            rcases mem_image.mp hr with ⟨q, _, rfl⟩
            exact hphi1_mem q
  -- 5. Evaluate the Codom sum explicitly!
  have hCodom_le : (∑ r ∈ Codom, probAlive p (r.2.2 ∪ insert r.1.2 r.2.1)) / (2 : ℝ) ^ n ≤
      (1 / 2 : ℝ) * p * (1 + p) ^ (w - 1) * totalInfluence f := by
    have hCodom_eq : ∑ r ∈ Codom, probAlive p (r.2.2 ∪ insert r.1.2 r.2.1) =
        ∑ x' : Cube n, ∑ v : Fin n,
          (if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) *
          (∑ W ∈ ((firstSat (flipCoord x' v)).erase v).powerset,
            ∑ F' ∈ (insert v W)ᶜ.powerset, probAlive p (F' ∪ insert v W)) := by
      rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun x' _ => sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_prod_type]
      by_cases hpiv : f x' = -1 ∧ f (flipCoord x' v) = 1
      · rw [if_pos hpiv, one_mul]
        have h1 : ∀ W : Finset (Fin n),
            ∑ F' : Finset (Fin n),
              (if (f x' = -1 ∧ f (flipCoord x' v) = 1) ∧ W ⊆ (firstSat (flipCoord x' v)).erase v ∧
                F' ⊆ (insert v W)ᶜ then probAlive p (F' ∪ insert v W) else 0) =
            if W ∈ ((firstSat (flipCoord x' v)).erase v).powerset then
              ∑ F' ∈ (insert v W)ᶜ.powerset, probAlive p (F' ∪ insert v W) else 0 := by
          intro W
          by_cases hW : W ⊆ (firstSat (flipCoord x' v)).erase v
          · rw [if_pos (mem_powerset.mpr hW)]
            have hcond : ∀ F' : Finset (Fin n),
                ((f x' = -1 ∧ f (flipCoord x' v) = 1) ∧ W ⊆ (firstSat (flipCoord x' v)).erase v ∧
                  F' ⊆ (insert v W)ᶜ) ↔ F' ∈ (insert v W)ᶜ.powerset := by
              intro F'; simp [hpiv, hW]
            simp_rw [hcond, ← sum_filter]
            congr 1; ext F'; simp
          · rw [if_neg (by simpa using hW)]
            exact sum_eq_zero fun F' _ => by simp [hW]
        simp_rw [h1, ← sum_filter]
        congr 1; ext W; simp
      · rw [if_neg hpiv, zero_mul]
        exact sum_eq_zero fun W _ => sum_eq_zero fun F' _ => by simp [hpiv]
    rw [hCodom_eq]
    have hinner_piv : ∀ (x' : Cube n) (v : Fin n),
        (if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) *
        (∑ W ∈ ((firstSat (flipCoord x' v)).erase v).powerset,
          ∑ F' ∈ (insert v W)ᶜ.powerset, probAlive p (F' ∪ insert v W)) ≤
        (if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) * (p * (1 + p) ^ (w - 1)) := by
      intro x' v
      by_cases hpiv : f x' = -1 ∧ f (flipCoord x' v) = 1
      · rw [if_pos hpiv, one_mul, one_mul]
        have h1 : ∀ W ∈ ((firstSat (flipCoord x' v)).erase v).powerset,
            ∑ F' ∈ (insert v W)ᶜ.powerset, probAlive p (F' ∪ insert v W) = p ^ (W.card + 1) := by
          intro W hW
          rw [sum_probAlive_union_disjoint]
          have hvnot : v ∉ W := fun h => notMem_erase v _ (mem_powerset.mp hW h)
          rw [card_insert_of_notMem hvnot]
        rw [sum_congr rfl h1, sum_pow_succ_powerset]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) ?_) hp0
        -- Prove v ∈ firstSat (flipCoord x' v) since f x' = -1 and f (x'^v) = 1
        have hv_mem : v ∈ firstSat (flipCoord x' v) := by
          have hex : ∃ c ∈ C, c.holds (flipCoord x' v) = true := by
            have h2 := hpiv.2; unfold f dnfEval at h2
            by_contra hno; rw [if_neg hno] at h2; norm_num at h2
          cases hfs : C.find? (fun c => c.holds (flipCoord x' v)) with
          | none =>
              rcases hex with ⟨c, hcC, hch⟩
              have := List.find?_eq_none.mp hfs c hcC; simp [hch] at this
          | some cstar =>
              have hfs_eq : firstSat (flipCoord x' v) = cstar.vars := by dsimp [firstSat]; rw [hfs]
              rw [hfs_eq]
              have hcstar_C : cstar ∈ C := List.mem_of_find?_eq_some hfs
              have hcstar_holds : cstar.holds (flipCoord x' v) = true :=
                List.find?_some (p := fun (c : SignedClause n) => c.holds (flipCoord x' v)) hfs
              by_contra hvnot
              have hholds_x' : cstar.holds x' = true := by
                simp only [SignedClause.holds, decide_eq_true_eq] at hcstar_holds ⊢
                intro i hi
                have hne : i ≠ v := fun h => hvnot (h ▸ hi)
                have := hcstar_holds i hi; simpa [flipCoord, hne] using this
              have hfx'1 : f x' = 1 := by unfold f dnfEval; rw [if_pos ⟨cstar, hcstar_C, hholds_x'⟩]
              linarith [hpiv.1]
        have hcard := hfirstSat_card (flipCoord x' v)
        rw [card_erase_of_mem hv_mem]; omega
      · rw [if_neg hpiv, zero_mul, zero_mul]
    have hsum_le : ∑ x' : Cube n, ∑ v : Fin n,
        (if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) *
        (∑ W ∈ ((firstSat (flipCoord x' v)).erase v).powerset,
          ∑ F' ∈ (insert v W)ᶜ.powerset, probAlive p (F' ∪ insert v W)) ≤
        (∑ x' : Cube n, ∑ v : Fin n, if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) *
          (p * (1 + p) ^ (w - 1)) := by
      calc
        _ ≤ ∑ x' : Cube n, ∑ v : Fin n,
            (if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) * (p * (1 + p) ^ (w - 1)) :=
          sum_le_sum fun x' _ => sum_le_sum fun v _ => hinner_piv x' v
        _ = (∑ x' : Cube n, ∑ v : Fin n, if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) *
              (p * (1 + p) ^ (w - 1)) := by
          rw [sum_mul]; refine sum_congr rfl fun x' _ => by rw [sum_mul]
    have hdiv := div_le_div_of_nonneg_right hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    have hrhs_eq : ((∑ x' : Cube n, ∑ v : Fin n, if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) *
          (p * (1 + p) ^ (w - 1))) / (2 : ℝ) ^ n =
        (1 / 2 : ℝ) * p * (1 + p) ^ (w - 1) * totalInfluence f := by
      rw [mul_div_right_comm]
      change expect (fun x' => ∑ v : Fin n, if f x' = -1 ∧ f (flipCoord x' v) = 1 then (1 : ℝ) else 0) *
        (p * (1 + p) ^ (w - 1)) = _
      rw [expect_neg_pivotal_eq_half_totalInfluence hf]; ring
    linarith
  rw [hlhs_eq]
  exact (div_le_div_of_nonneg_right hinj_le (by positivity)).trans hCodom_le

private lemma cdtStages_length_le {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n))
    (x : Cube n) : (cdtStages C F x).length ≤ n := by
  have h1 := cdtStages_subset_and_disjoint C F x
  have hsum : ((cdtStages C F x).map (fun p => p.2.card)).sum ≤ F.card := by
    have hgen : ∀ (L : List (SignedClause n × Finset (Fin n))),
        (∀ p ∈ L, p.2 ⊆ F) → L.Pairwise (fun p q => Disjoint p.2 q.2) →
        (L.map (fun p => p.2.card)).sum ≤
          (L.foldr (fun (p : SignedClause n × Finset (Fin n)) (acc : Finset (Fin n)) => p.2 ∪ acc) ∅).card ∧
        L.foldr (fun (p : SignedClause n × Finset (Fin n)) (acc : Finset (Fin n)) => p.2 ∪ acc) ∅ ⊆ F := by
      intro L; induction L with
      | nil => intro _ _; simp
      | cons hd tl ih =>
          intro hsub hpw; rw [List.pairwise_cons] at hpw
          have ht := ih (fun q hq => hsub q (by simp [hq])) hpw.2
          have hdisj : Disjoint hd.2 (tl.foldr (fun p acc => p.2 ∪ acc) ∅) :=
            disjoint_foldr_union Prod.snd hd.2 tl hpw.1
          simp only [List.map_cons, List.sum_cons, List.foldr_cons]
          rw [card_union_of_disjoint hdisj]
          exact ⟨by omega, union_subset (hsub hd (by simp)) ht.2⟩
    have hr := hgen (cdtStages C F x) (fun p hp => (h1.1 p hp).2.1) h1.2
    exact hr.1.trans (card_le_card hr.2)
  have hge : (cdtStages C F x).length ≤ ((cdtStages C F x).map (fun p => p.2.card)).sum := by
    have hgen : ∀ (L : List (SignedClause n × Finset (Fin n))),
        (∀ p ∈ L, p.2.Nonempty) → L.length ≤ (L.map (fun p => p.2.card)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons hd tl ih =>
          intro hne; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := card_pos.mpr (hne hd (by simp)); have := ih (fun q hq => hne q (by simp [hq])); omega
    exact hgen (cdtStages C F x) (fun p hp => (h1.1 p hp).2.2.2)
  have hFn : F.card ≤ n := by simpa using card_le_univ F
  omega

private def cdtGstage {n : ℕ} (x : Cube n) (p_a : SignedClause n × Finset (Fin n)) : Finset (Fin n) :=
  p_a.2.filter (fun z => x z = p_a.1.val z)

private def cdtSstage {n : ℕ} (x : Cube n) (p_a : SignedClause n × Finset (Fin n)) : Finset (Fin n) :=
  p_a.2.filter (fun z => x z ≠ p_a.1.val z)

private noncomputable def cdtSrest {n : ℕ} (x : Cube n) (p_a : SignedClause n × Finset (Fin n)) :
    Finset (Fin n) :=
  if h : (cdtSstage x p_a).Nonempty then (cdtSstage x p_a).erase ((cdtSstage x p_a).min' h) else ∅

private abbrev StageTuple (n : ℕ) := (Cube n × Finset (Fin n)) × (Fin (n + 1) × Fin n)

private noncomputable def cdtStageCod {n : ℕ} (C : List (SignedClause n)) : Finset (StageTuple n) :=
  univ.filter fun t =>
    dnfEval C t.1.1 = -1 ∧
    ∃ (ha : t.2.1.val < (cdtStages C t.1.2 t.1.1).length),
      t.2.2 ∈ ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.vars \
              ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).2

private lemma cdt_probAlive_erase {n : ℕ} {p : ℝ} (hp1 : p < 1)
    (F : Finset (Fin n)) (z : Fin n) (hz : z ∈ F) :
    probAlive p F = (p / (1 - p)) * probAlive p (F.erase z) := by
  have h1mp : (1 - p) ≠ 0 := by linarith
  unfold probAlive
  have hcardF : 1 ≤ F.card := card_pos.mpr ⟨z, hz⟩
  have hFle : F.card ≤ n := by simpa using card_le_univ F
  rw [card_erase_of_mem hz]
  have hp_pow : p ^ F.card = p * p ^ (F.card - 1) := by rw [← pow_succ']; congr 1; omega
  have hq_pow : (1 - p) ^ (n - (F.card - 1)) = (1 - p) * (1 - p) ^ (n - F.card) := by
    rw [← pow_succ']; congr 1; omega
  rw [hp_pow, hq_pow]; field_simp [h1mp]

private lemma cdt_z_not_prev {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n))
    (x : Cube n) (a : ℕ) (ha : a < (cdtStages C F x).length) (z : Fin n)
    (hz : z ∈ ((cdtStages C F x)[a]'ha).2) :
    z ∉ (Finset.univ.biUnion fun b : Fin a => ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2) := by
  simp only [mem_biUnion, mem_univ, true_and, not_exists]
  intro b hzb
  have hpw := List.pairwise_iff_getElem.mp (cdtStages_subset_and_disjoint C F x).2
  exact Finset.disjoint_left.mp (hpw b.val a (lt_trans b.isLt ha) ha b.isLt) hzb hz

private lemma cdt_stage_nf {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n))
    (x : Cube n) (a : ℕ) (ha : a < (cdtStages C F x).length) :
    let Uprev := Finset.univ.biUnion fun b : Fin a => ((cdtStages C F x)[b.val]'(lt_trans b.isLt ha)).2
    let p_a := (cdtStages C F x)[a]'ha
    p_a.1.falsified (F \ Uprev) x = false ∧ p_a.2 = p_a.1.vars ∩ (F \ Uprev) := by
  induction a generalizing F with
  | zero =>
      intro Uprev p_a
      have hU0 : Uprev = ∅ := by simp [Uprev]
      rw [hU0, sdiff_empty]
      generalize hlen : cdtStages C F x = L at ha p_a
      unfold cdtStages at hlen
      cases hf1 : C.find? (fun c => !c.falsified F x) with
      | none => rw [hf1] at hlen; subst hlen; simp at ha
      | some c₀ =>
          rw [hf1] at hlen; dsimp only at hlen
          split_ifs at hlen with hV₀
          · subst hlen
            have hnf : c₀.falsified F x = false := by have := List.find?_some hf1; simpa using this
            exact ⟨hnf, rfl⟩
          · subst hlen; simp at ha
  | succ a iha =>
      intro Uprev p_a
      have h0lt : 0 < (cdtStages C F x).length := lt_trans (Nat.zero_lt_succ a) ha
      have hstep0 : ∃ c₀, C.find? (fun c => !c.falsified F x) = some c₀ ∧
          (c₀.vars ∩ F).Nonempty ∧
          cdtStages C F x = (c₀, c₀.vars ∩ F) :: cdtStages C (F \ (c₀.vars ∩ F)) x := by
        generalize hlen : cdtStages C F x = L at h0lt
        unfold cdtStages at hlen
        cases hf1 : C.find? (fun c => !c.falsified F x) with
        | none => rw [hf1] at hlen; subst hlen; simp at h0lt
        | some c₀ =>
            rw [hf1] at hlen; dsimp only at hlen
            split_ifs at hlen with hV₀
            · exact ⟨c₀, rfl, hV₀, hlen.symm⟩
            · subst hlen; simp at h0lt
      rcases hstep0 with ⟨c₀, _, _, hL_eq⟩
      set V₀ := c₀.vars ∩ F
      have ha_tail : a < (cdtStages C (F \ V₀) x).length := by
        have := ha; rw [hL_eq, List.length_cons] at this; omega
      have hpa_eq : p_a = (cdtStages C (F \ V₀) x)[a]'ha_tail := by dsimp [p_a]; simp [hL_eq]
      have hU_eq : F \ Uprev = (F \ V₀) \ (Finset.univ.biUnion fun b : Fin a =>
          ((cdtStages C (F \ V₀) x)[b.val]'(lt_trans b.isLt ha_tail)).2) := by
        ext i; simp only [Uprev, mem_sdiff, mem_biUnion, mem_univ, true_and, not_exists]
        constructor
        · rintro ⟨hiF, hnot⟩
          refine ⟨⟨hiF, by simpa [hL_eq, V₀] using hnot 0⟩, fun b => ?_⟩
          simpa [hL_eq] using hnot b.succ
        · rintro ⟨⟨hiF, hiV₀⟩, hnot⟩
          refine ⟨hiF, fun b => ?_⟩
          refine Fin.cases ?_ (fun b' => ?_) b
          · simpa [hL_eq, V₀] using hiV₀
          · simpa [hL_eq] using hnot b'
      rw [hpa_eq, hU_eq]
      exact iha (F \ V₀) ha_tail

private lemma cdt_stageCod_sum_le {n w : ℕ} (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ t ∈ cdtStageCod C, probAlive p t.1.2) / (2 : ℝ) ^ n ≤
      ((w - 1 : ℕ) : ℝ) * ∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - dnfEval C x) / 2) * ((cdtStages C F x).length : ℝ)) := by
  let f := dnfEval C
  have hf : IsBoolean f := isBoolean_dnfEval C
  unfold GrossLSICut.expect
  simp_rw [mul_div_assoc', ← sum_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hrew : ∑ t ∈ cdtStageCod C, probAlive p t.1.2 =
      ∑ x : Cube n, ∑ F : Finset (Fin n), ∑ a : Fin (n + 1),
        if hx : f x = -1 then
          if ha : a.val < (cdtStages C F x).length then
            ((((cdtStages C F x)[a.val]'ha).1.vars \ ((cdtStages C F x)[a.val]'ha).2).card : ℝ) *
              probAlive p F
          else 0
        else 0 := by
    unfold cdtStageCod
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    by_cases hx : f x = -1
    · rw [dif_pos hx]
      by_cases ha : a.val < (cdtStages C F x).length
      · rw [dif_pos ha]
        have hiff : ∀ z : Fin n,
            (dnfEval C x = -1 ∧ ∃ (ha' : a.val < (cdtStages C F x).length),
              z ∈ ((cdtStages C F x)[a.val]'ha').1.vars \ ((cdtStages C F x)[a.val]'ha').2) ↔
            z ∈ ((cdtStages C F x)[a.val]'ha).1.vars \ ((cdtStages C F x)[a.val]'ha).2 := by
          intro z; simp [f] at hx; simp [hx, ha]
        simp_rw [hiff, ← sum_filter, sum_const, nsmul_eq_mul]
        have hfeq : univ.filter (fun z : Fin n =>
            z ∈ ((cdtStages C F x)[a.val]'ha).1.vars \ ((cdtStages C F x)[a.val]'ha).2) =
            ((cdtStages C F x)[a.val]'ha).1.vars \ ((cdtStages C F x)[a.val]'ha).2 := by ext z; simp
        rw [hfeq]
      · rw [dif_neg ha]; exact sum_eq_zero fun z _ => by simp [ha]
    · rw [dif_neg hx]; exact sum_eq_zero fun z _ => by simp [f] at hx; simp [hx]
  rw [hrew, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun F _ => sum_le_sum fun x _ => ?_
  rcases hf x with hx1 | hx1
  · have h0 : ∀ a : Fin (n + 1), (if hx : f x = -1 then
        if ha : a.val < (cdtStages C F x).length then
          ((((cdtStages C F x)[a.val]'ha).1.vars \ ((cdtStages C F x)[a.val]'ha).2).card : ℝ) *
            probAlive p F
        else 0 else 0) = 0 := fun a => by rw [dif_neg (by rw [hx1]; norm_num)]
    simp_rw [h0]; dsimp only [f] at hx1; simp [hx1]
  · have hle_a : ∀ a : Fin (n + 1),
        (if hx : f x = -1 then
          if ha : a.val < (cdtStages C F x).length then
            ((((cdtStages C F x)[a.val]'ha).1.vars \ ((cdtStages C F x)[a.val]'ha).2).card : ℝ) *
              probAlive p F
          else 0 else 0) ≤
        if a.val < (cdtStages C F x).length then ((w - 1 : ℕ) : ℝ) * probAlive p F else 0 := by
      intro a; rw [dif_pos hx1]
      by_cases ha : a.val < (cdtStages C F x).length
      · rw [dif_pos ha, if_pos ha]
        refine mul_le_mul_of_nonneg_right ?_ (probAlive_nonneg hp0 hp1 F)
        have hp_prop := (cdtStages_subset_and_disjoint C F x).1 _ (List.getElem_mem ha)
        have hcw := hwidth _ hp_prop.1
        have hVne := card_pos.mpr hp_prop.2.2.2
        have hcard : (((cdtStages C F x)[a.val]'ha).1.vars \ ((cdtStages C F x)[a.val]'ha).2).card ≤ w - 1 := by
          rw [card_sdiff_of_subset hp_prop.2.2.1]; omega
        exact_mod_cast hcard
      · rw [dif_neg ha, if_neg ha]
    refine (sum_le_sum fun a _ => hle_a a).trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun a : Fin (n + 1) => a.val < (cdtStages C F x).length)).card =
        (cdtStages C F x).length := by
      have hle := cdtStages_length_le C F x
      trans (Finset.range (cdtStages C F x).length).card
      · refine Finset.card_bij (fun a _ => a.val)
          (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
          (fun a₁ _ a₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by have := mem_range.mp hk; omega⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
      · exact card_range _
    dsimp only [f] at hx1; rw [hcard, hx1]; ring

private lemma cdt_s1_le {n : ℕ} (C : List (SignedClause n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - dnfEval C x) / 2) *
        (((cdtStages C F x).map (fun p_a =>
          ((cdtSrest x p_a).filter (fun z => dnfEval C (flipCoord x z) = 1)).card)).sum : ℝ)) ≤
      (1 / 2 : ℝ) * p * totalInfluence (dnfEval C) := by
  let f := dnfEval C
  have hf : IsBoolean f := isBoolean_dnfEval C
  have hpt : ∀ (F : Finset (Fin n)) (x : Cube n),
      ((1 - f x) / 2) *
        (((cdtStages C F x).map (fun p_a =>
          ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum : ℝ) ≤
      ∑ v : Fin n, if v ∈ F ∧ f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0 := by
    intro F x
    rcases hf x with hx1 | hx1
    · rw [hx1]; norm_num
    · have h1m : (1 - (-1 : ℝ)) / 2 = 1 := by norm_num
      rw [hx1, h1m, one_mul]
      have hdisj_sum : ((cdtStages C F x).map (fun p_a =>
            ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum ≤
          (F.filter (fun v => f (flipCoord x v) = 1)).card := by
        have h1 := cdtStages_subset_and_disjoint C F x
        have hsub_srest : ∀ p_a : SignedClause n × Finset (Fin n),
            (cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1) ⊆ p_a.2 := by
          intro p_a z hz
          have hz1 := (mem_filter.mp hz).1
          unfold cdtSrest at hz1
          split_ifs at hz1 with hne
          · exact (mem_filter.mp (mem_of_mem_erase hz1)).1
          · simp at hz1
        have hgen : ∀ (L : List (SignedClause n × Finset (Fin n))),
            (∀ p_a ∈ L, p_a.2 ⊆ F) → L.Pairwise (fun a b => Disjoint a.2 b.2) →
            (L.map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum ≤
              (L.foldr (fun (p_a : SignedClause n × Finset (Fin n)) (acc : Finset (Fin n)) =>
                ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)) ∪ acc) ∅).card ∧
            L.foldr (fun (p_a : SignedClause n × Finset (Fin n)) (acc : Finset (Fin n)) =>
                ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)) ∪ acc) ∅ ⊆
              F.filter (fun v => f (flipCoord x v) = 1) := by
          intro L; induction L with
          | nil => intro _ _; simp
          | cons hd tl ih =>
              intro hsub hpw; rw [List.pairwise_cons] at hpw
              have ht := ih (fun q hq => hsub q (by simp [hq])) hpw.2
              have hdisj : Disjoint ((cdtSrest x hd).filter (fun z => f (flipCoord x z) = 1))
                  (tl.foldr (fun p_a acc => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)) ∪ acc) ∅) :=
                disjoint_foldr_union (fun p_a => (cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1))
                  _ tl (fun q hq => Disjoint.mono (hsub_srest hd) (hsub_srest q) (hpw.1 q hq))
              simp only [List.map_cons, List.sum_cons, List.foldr_cons]
              rw [card_union_of_disjoint hdisj]
              refine ⟨by omega, union_subset (fun z hz => mem_filter.mpr
                ⟨hsub hd (by simp) (hsub_srest hd hz), (mem_filter.mp hz).2⟩) ht.2⟩
        have hr := hgen (cdtStages C F x) (fun p hp => (h1.1 p hp).2.1) h1.2
        exact hr.1.trans (card_le_card hr.2)
      have hrhs : ∑ v : Fin n, (if v ∈ F ∧ (-1 : ℝ) = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) =
          ((F.filter (fun v => f (flipCoord x v) = 1)).card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext v; simp
      rw [hrhs]; exact_mod_cast hdisj_sum
  have h1 : ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - f x) / 2) *
        (((cdtStages C F x).map (fun p_a =>
          ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum : ℝ)) ≤
      ∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ∑ v : Fin n, if v ∈ F ∧ f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) :=
    sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (expect_mono (hpt F)) (probAlive_nonneg hp0 hp1 F)
  refine h1.trans (le_of_eq ?_)
  simp_rw [expect_sum, mul_sum]
  rw [sum_comm]
  have hper_v : ∀ v : Fin n,
      ∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => if v ∈ F ∧ f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) =
      p * expect (fun x => if f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) := by
    intro v
    have hfactor : ∀ F : Finset (Fin n),
        probAlive p F * expect (fun x => if v ∈ F ∧ f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) =
        (if v ∈ F then probAlive p F else 0) * expect (fun x => if f x = -1 ∧ f (flipCoord x v) = 1 then (1 : ℝ) else 0) := by
      intro F; by_cases hv : v ∈ F <;> simp [hv, GrossLSICut.expect_const]
    simp_rw [hfactor, ← sum_mul]
    congr 1
    rw [← sum_filter]
    have hbij : ∑ F ∈ univ.filter (fun F : Finset (Fin n) => v ∈ F), probAlive p F =
        ∑ F' ∈ ({v} : Finset (Fin n))ᶜ.powerset, probAlive p (F' ∪ {v}) := by
      refine Finset.sum_nbij' (fun F => F.erase v) (fun F' => F' ∪ {v})
        (fun F _ => mem_powerset.mpr fun i hi => mem_compl.mpr (by simp [(mem_erase.mp hi).1]))
        (fun F' _ => mem_filter.mpr ⟨mem_univ _, by simp⟩)
        (fun F hF => by ext i; by_cases hiv : i = v <;> simp [hiv, (mem_filter.mp hF).2])
        (fun F' hF' => by
          have hvnot : v ∉ F' := fun h => by have := mem_compl.mp (mem_powerset.mp hF' h); simp at this
          ext i; by_cases hiv : i = v <;> simp [hiv, hvnot])
        (fun F hF => by congr 1; ext i; by_cases hiv : i = v <;> simp [hiv, (mem_filter.mp hF).2])
    rw [hbij, sum_probAlive_union_disjoint]; simp
  simp_rw [hper_v, ← mul_sum, ← expect_sum, expect_neg_pivotal_eq_half_totalInfluence hf]
  ring

private lemma cdt_g_le {n w : ℕ} (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - dnfEval C x) / 2) *
        (((cdtStages C F x).map (fun p_a => (cdtGstage x p_a).card)).sum : ℝ)) ≤
      (((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
        ∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - dnfEval C x) / 2) * ((cdtStages C F x).length : ℝ)) := by
  let f := dnfEval C
  have hf : IsBoolean f := isBoolean_dnfEval C
  have h1mp : 0 < 1 - p := by linarith
  let GDom : Finset (StageTuple n) := univ.filter fun t =>
    f t.1.1 = -1 ∧ ∃ (ha : t.2.1.val < (cdtStages C t.1.2 t.1.1).length),
      t.2.2 ∈ cdtGstage t.1.1 ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha)
  let phi2 : StageTuple n → StageTuple n := fun t => ((t.1.1, t.1.2.erase t.2.2), (t.2.1, t.2.2))
  have hphi2_mem : ∀ t ∈ GDom, phi2 t ∈ cdtStageCod C := by
    intro t ht
    rcases (mem_filter.mp ht).2 with ⟨hfx, ha, hzG⟩
    have hzV : t.2.2 ∈ ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).2 := (mem_filter.mp hzG).1
    have hxz : t.1.1 t.2.2 = ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.val t.2.2 := (mem_filter.mp hzG).2
    have hst := cdt_stage_nf C t.1.2 t.1.1 t.2.1.val ha
    set Uprev := Finset.univ.biUnion fun b : Fin t.2.1.val =>
      ((cdtStages C t.1.2 t.1.1)[b.val]'(lt_trans b.isLt ha)).2
    have hz_nprev : t.2.2 ∉ Uprev := cdt_z_not_prev C t.1.2 t.1.1 t.2.1.val ha t.2.2 hzV
    obtain ⟨s₀, hs₀⟩ := (cdtStages_falsified_set C t.1.2 t.1.1 hfx _ (List.getElem_mem ha)).1
    have hs₀_ne_z : s₀ ≠ t.2.2 := fun h => (mem_filter.mp hs₀).2 (h ▸ hxz)
    have hs₀_in_F : s₀ ∈ t.1.2 \ Uprev := (mem_inter.mp (hst.2 ▸ (mem_filter.mp hs₀).1)).2
    have hs₀_in_c : s₀ ∈ ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.vars :=
      (mem_inter.mp (hst.2 ▸ (mem_filter.mp hs₀).1)).1
    have hnf_er : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified
        ((t.1.2.erase t.2.2) \ Uprev) t.1.1 = false := by
      by_contra hnot
      have htrue : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified
          ((t.1.2.erase t.2.2) \ Uprev) t.1.1 = true := by
        cases h : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified
          ((t.1.2.erase t.2.2) \ Uprev) t.1.1 <;> simp_all
      simp only [SignedClause.falsified, decide_eq_true_eq] at htrue
      rcases htrue with ⟨i, hiV, hiNot, hxi⟩
      have hne_z : i ≠ t.2.2 := fun h => hxi (h ▸ hxz)
      have hiNotF : i ∉ t.1.2 \ Uprev := fun h => hiNot (by
        simp only [mem_sdiff, mem_erase] at h ⊢; exact ⟨⟨hne_z, h.1⟩, h.2⟩)
      have hf1 : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified (t.1.2 \ Uprev) t.1.1 = true := by
        simp only [SignedClause.falsified, decide_eq_true_eq]; exact ⟨i, hiV, hiNotF, hxi⟩
      dsimp only at hst
      rw [hf1] at hst; cases hst.1
    have hne_er : (((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.vars ∩
        ((t.1.2.erase t.2.2) \ Uprev)).Nonempty :=
      ⟨s₀, mem_inter.mpr ⟨hs₀_in_c, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hs₀_ne_z, (mem_sdiff.mp hs₀_in_F).1⟩,
        (mem_sdiff.mp hs₀_in_F).2⟩⟩⟩
    obtain ⟨ha', hca', hVa'⟩ := cdtStages_prefix_preserved C t.2.1.val t.1.2
      (t.1.2.erase t.2.2) t.1.1 t.1.1 ha (erase_subset _ _) (fun _ _ => rfl)
      (fun b hb => ⟨fun i hi => mem_erase.mpr ⟨fun h => hz_nprev (mem_biUnion.mpr ⟨⟨b, hb⟩, mem_univ _, h ▸ hi⟩),
        ((cdtStages_subset_and_disjoint C t.1.2 t.1.1).1 _ (List.getElem_mem _)).2.1 hi⟩, fun _ _ => rfl⟩)
      hnf_er hne_er
    unfold cdtStageCod; rw [mem_filter]
    refine ⟨mem_univ _, hfx, ha', mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · dsimp only [phi2]; rw [hca']; exact ((cdtStages_subset_and_disjoint C t.1.2 t.1.1).1 _ (List.getElem_mem ha)).2.2.1 hzV
    · dsimp only [phi2]; rw [hVa']; simp
  have hphi2_inj : Set.InjOn phi2 (GDom : Set (StageTuple n)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp [phi2] at heq
    have hx := (Prod.mk.inj (Prod.mk.inj heq).1).1
    have hF := (Prod.mk.inj (Prod.mk.inj heq).1).2
    have ha := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hz := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hz₁ : t₁.2.2 ∈ t₁.1.2 := by
      rcases (mem_filter.mp ht₁).2.2 with ⟨ha₁, hzG⟩
      exact ((cdtStages_subset_and_disjoint C t₁.1.2 t₁.1.1).1 _ (List.getElem_mem ha₁)).2.1 (mem_filter.mp hzG).1
    have hz₂ : t₂.2.2 ∈ t₂.1.2 := by
      rcases (mem_filter.mp ht₂).2.2 with ⟨ha₂, hzG⟩
      exact ((cdtStages_subset_and_disjoint C t₂.1.2 t₂.1.1).1 _ (List.getElem_mem ha₂)).2.1 (mem_filter.mp hzG).1
    have hFeq : t₁.1.2 = t₂.1.2 := by rw [← insert_erase hz₁, ← insert_erase hz₂, hF, hz]
    exact Prod.ext (Prod.ext hx hFeq) (Prod.ext ha hz)
  have hlhs_G : ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - f x) / 2) *
        (((cdtStages C F x).map (fun p_a => (cdtGstage x p_a).card)).sum : ℝ)) =
      (∑ t ∈ GDom, probAlive p t.1.2) / (2 : ℝ) ^ n := by
    unfold GrossLSICut.expect; simp_rw [mul_div_assoc', ← sum_div]; congr 1; simp_rw [mul_sum]
    rw [sum_comm]
    dsimp [GDom]; rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_prod_type]
    rcases hf x with hx1 | hx1
    · have hne : f x ≠ -1 := by rw [hx1]; norm_num
      have h0 : ∀ a : Fin (n + 1), ∑ z : Fin n,
          (if f x = -1 ∧ ∃ (ha : a.val < (cdtStages C F x).length),
            z ∈ cdtGstage x ((cdtStages C F x)[a.val]'ha) then probAlive p F else 0) = 0 :=
        fun a => sum_eq_zero fun z _ => by simp [hne]
      simp_rw [h0]; simp [hx1]
    · have hpa : ∀ a : Fin (n + 1), ∑ z : Fin n,
          (if f x = -1 ∧ ∃ (ha : a.val < (cdtStages C F x).length),
            z ∈ cdtGstage x ((cdtStages C F x)[a.val]'ha) then probAlive p F else 0) =
          (if ha : a.val < (cdtStages C F x).length then
            ((cdtGstage x ((cdtStages C F x)[a.val]'ha)).card : ℝ) else 0) * probAlive p F := by
        intro a; by_cases ha : a.val < (cdtStages C F x).length
        · rw [dif_pos ha]
          have hiff : ∀ z : Fin n,
              (f x = -1 ∧ ∃ (ha' : a.val < (cdtStages C F x).length),
                z ∈ cdtGstage x ((cdtStages C F x)[a.val]'ha')) ↔
              z ∈ cdtGstage x ((cdtStages C F x)[a.val]'ha) := fun z => by simp [hx1, ha]
          simp_rw [hiff, ← sum_filter, sum_const, nsmul_eq_mul]
          have hfeq : univ.filter (fun z : Fin n => z ∈ cdtGstage x ((cdtStages C F x)[a.val]'ha)) =
              cdtGstage x ((cdtStages C F x)[a.val]'ha) := by ext z; simp
          rw [hfeq]
        · rw [dif_neg ha, zero_mul]; exact sum_eq_zero fun z _ => by simp [ha]
      simp_rw [hpa, ← sum_mul]
      rw [sum_fin_lt_eq_list_map_sum (cdtStages C F x)
        (fun p_a => ((cdtGstage x p_a).card : ℝ)) (cdtStages_length_le C F x)]
      have hcast : ((cdtStages C F x).map fun p_a => ((cdtGstage x p_a).card : ℝ)).sum =
          (((cdtStages C F x).map fun p_a => (cdtGstage x p_a).card).sum : ℝ) := by
        rw [Nat.cast_list_sum, List.map_map]; rfl
      rw [hcast, hx1]; ring
  have hG_inj : ∑ t ∈ GDom, probAlive p t.1.2 ≤ (p / (1 - p)) * ∑ s ∈ cdtStageCod C, probAlive p s.1.2 := by
    have h1 : ∑ t ∈ GDom, probAlive p t.1.2 = (p / (1 - p)) * ∑ t ∈ GDom, probAlive p (phi2 t).1.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rcases (mem_filter.mp ht).2.2 with ⟨ha, hzG⟩
      have hzF : t.2.2 ∈ t.1.2 :=
        ((cdtStages_subset_and_disjoint C t.1.2 t.1.1).1 _ (List.getElem_mem ha)).2.1 (mem_filter.mp hzG).1
      exact cdt_probAlive_erase hp1 t.1.2 t.2.2 hzF
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp0 h1mp.le)
    calc
      ∑ t ∈ GDom, probAlive p (phi2 t).1.2
          = ∑ s ∈ GDom.image phi2, probAlive p s.1.2 :=
            (Finset.sum_image (f := fun s : StageTuple n => probAlive p s.1.2) hphi2_inj).symm
      _ ≤ ∑ s ∈ cdtStageCod C, probAlive p s.1.2 := by
            refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_)
              (fun s _ _ => probAlive_nonneg hp0 hp1.le _)
            rcases mem_image.mp hs with ⟨t, ht, rfl⟩
            exact hphi2_mem t ht
  rw [hlhs_G]
  calc
    (∑ t ∈ GDom, probAlive p t.1.2) / (2 : ℝ) ^ n
        ≤ ((p / (1 - p)) * ∑ s ∈ cdtStageCod C, probAlive p s.1.2) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hG_inj (by positivity)
    _ = (p / (1 - p)) * ((∑ s ∈ cdtStageCod C, probAlive p s.1.2) / (2 : ℝ) ^ n) := by ring
    _ ≤ (p / (1 - p)) * (((w - 1 : ℕ) : ℝ) * ∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ))) :=
          mul_le_mul_of_nonneg_left (cdt_stageCod_sum_le C hwidth hp0 hp1.le) (div_nonneg hp0 h1mp.le)
    _ = (((w - 1 : ℕ) : ℝ) * p / (1 - p)) * ∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ)) := by ring

private lemma cdt_s0_le {n w : ℕ} (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - dnfEval C x) / 2) *
        (((cdtStages C F x).map (fun p_a =>
          ((cdtSrest x p_a).filter (fun z => dnfEval C (flipCoord x z) = -1)).card)).sum : ℝ)) ≤
      (((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
        ∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - dnfEval C x) / 2) * ((cdtStages C F x).length : ℝ)) := by
  let f := dnfEval C
  have hf : IsBoolean f := isBoolean_dnfEval C
  have h1mp : 0 < 1 - p := by linarith
  let S0Dom : Finset (StageTuple n) := univ.filter fun t =>
    f t.1.1 = -1 ∧ ∃ (ha : t.2.1.val < (cdtStages C t.1.2 t.1.1).length),
      t.2.2 ∈ (cdtSrest t.1.1 ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha)).filter
        (fun z => f (flipCoord t.1.1 z) = -1)
  let phi3 : StageTuple n → StageTuple n := fun t =>
    ((flipCoord t.1.1 t.2.2, t.1.2.erase t.2.2), (t.2.1, t.2.2))
  have hphi3_mem : ∀ t ∈ S0Dom, phi3 t ∈ cdtStageCod C := by
    intro t ht
    rcases (mem_filter.mp ht).2 with ⟨hfx, ha, hzS0⟩
    have hfz : f (flipCoord t.1.1 t.2.2) = -1 := (mem_filter.mp hzS0).2
    have hzR : t.2.2 ∈ cdtSrest t.1.1 ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha) := (mem_filter.mp hzS0).1
    have hSne : (cdtSstage t.1.1 ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha)).Nonempty :=
      (cdtStages_falsified_set C t.1.2 t.1.1 hfx _ (List.getElem_mem ha)).1
    unfold cdtSrest at hzR; rw [dif_pos hSne] at hzR
    set s₀ := (cdtSstage t.1.1 ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha)).min' hSne
    have hz_ne_s₀ : t.2.2 ≠ s₀ := (mem_erase.mp hzR).1
    have hzS : t.2.2 ∈ cdtSstage t.1.1 ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha) := mem_of_mem_erase hzR
    have hzV : t.2.2 ∈ ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).2 := (mem_filter.mp hzS).1
    have hxz_ne : t.1.1 t.2.2 ≠ ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.val t.2.2 := (mem_filter.mp hzS).2
    have hflip_sat : flipCoord t.1.1 t.2.2 t.2.2 = ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.val t.2.2 := by
      simp only [flipCoord, Function.update_self]
      cases h1 : t.1.1 t.2.2 <;> cases h2 : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.val t.2.2 <;> simp_all
    have hst := cdt_stage_nf C t.1.2 t.1.1 t.2.1.val ha
    set Uprev := Finset.univ.biUnion fun b : Fin t.2.1.val =>
      ((cdtStages C t.1.2 t.1.1)[b.val]'(lt_trans b.isLt ha)).2
    have hz_nprev : t.2.2 ∉ Uprev := cdt_z_not_prev C t.1.2 t.1.1 t.2.1.val ha t.2.2 hzV
    have hzF : t.2.2 ∈ t.1.2 :=
      ((cdtStages_subset_and_disjoint C t.1.2 t.1.1).1 _ (List.getElem_mem ha)).2.1 hzV
    have hs₀_mem : s₀ ∈ cdtSstage t.1.1 ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha) := min'_mem _ hSne
    have hs₀_in_F : s₀ ∈ t.1.2 \ Uprev := (mem_inter.mp (hst.2 ▸ (mem_filter.mp hs₀_mem).1)).2
    have hs₀_in_c : s₀ ∈ ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.vars :=
      (mem_inter.mp (hst.2 ▸ (mem_filter.mp hs₀_mem).1)).1
    have hnf_er : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified
        ((t.1.2.erase t.2.2) \ Uprev) (flipCoord t.1.1 t.2.2) = false := by
      by_contra hnot
      have htrue : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified
          ((t.1.2.erase t.2.2) \ Uprev) (flipCoord t.1.1 t.2.2) = true := by
        cases h : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified
          ((t.1.2.erase t.2.2) \ Uprev) (flipCoord t.1.1 t.2.2) <;> simp_all
      simp only [SignedClause.falsified, decide_eq_true_eq] at htrue
      rcases htrue with ⟨i, hiV, hiNot, hxi⟩
      have hne_z : i ≠ t.2.2 := fun h => hxi (h ▸ hflip_sat)
      have hiNotF : i ∉ t.1.2 \ Uprev := fun h => hiNot (by
        simp only [mem_sdiff, mem_erase] at h ⊢; exact ⟨⟨hne_z, h.1⟩, h.2⟩)
      have hxi' : t.1.1 i ≠ ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.val i := by
        simpa [flipCoord, hne_z] using hxi
      have hf1 : ((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.falsified (t.1.2 \ Uprev) t.1.1 = true := by
        simp only [SignedClause.falsified, decide_eq_true_eq]; exact ⟨i, hiV, hiNotF, hxi'⟩
      dsimp only at hst
      rw [hf1] at hst; cases hst.1
    have hne_er : (((cdtStages C t.1.2 t.1.1)[t.2.1.val]'ha).1.vars ∩
        ((t.1.2.erase t.2.2) \ Uprev)).Nonempty :=
      ⟨s₀, mem_inter.mpr ⟨hs₀_in_c, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz_ne_s₀.symm, (mem_sdiff.mp hs₀_in_F).1⟩,
        (mem_sdiff.mp hs₀_in_F).2⟩⟩⟩
    obtain ⟨ha', hca', hVa'⟩ := cdtStages_prefix_preserved C t.2.1.val t.1.2
      (t.1.2.erase t.2.2) t.1.1 (flipCoord t.1.1 t.2.2) ha (erase_subset _ _)
      (fun i hiF => by have hne : i ≠ t.2.2 := fun h => hiF (h ▸ hzF); simp [flipCoord, hne])
      (fun b hb =>
        ⟨fun i hi => mem_erase.mpr ⟨fun h => hz_nprev (mem_biUnion.mpr ⟨⟨b, hb⟩, mem_univ _, h ▸ hi⟩),
          ((cdtStages_subset_and_disjoint C t.1.2 t.1.1).1 _ (List.getElem_mem _)).2.1 hi⟩,
         fun i hi => by
          have hne : i ≠ t.2.2 := fun h => hz_nprev (mem_biUnion.mpr ⟨⟨b, hb⟩, mem_univ _, h ▸ hi⟩)
          simp [flipCoord, hne]⟩)
      hnf_er hne_er
    unfold cdtStageCod; rw [mem_filter]
    refine ⟨mem_univ _, hfz, ha', mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · dsimp only [phi3]; rw [hca']; exact ((cdtStages_subset_and_disjoint C t.1.2 t.1.1).1 _ (List.getElem_mem ha)).2.2.1 hzV
    · dsimp only [phi3]; rw [hVa']; simp
  have hphi3_inj : Set.InjOn phi3 (S0Dom : Set (StageTuple n)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp [phi3] at heq
    have hx := (Prod.mk.inj (Prod.mk.inj heq).1).1
    have hF := (Prod.mk.inj (Prod.mk.inj heq).1).2
    have ha := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hz := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hxeq : t₁.1.1 = t₂.1.1 := by
      have := congrArg (fun y => flipCoord y t₁.2.2) hx
      rw [flipCoord_involutive, hz, flipCoord_involutive] at this
      exact this
    have hz₁ : t₁.2.2 ∈ t₁.1.2 := by
      rcases (mem_filter.mp ht₁).2.2 with ⟨ha₁, hzS0⟩
      have hzR := (mem_filter.mp hzS0).1
      unfold cdtSrest at hzR; split_ifs at hzR with hne
      · exact ((cdtStages_subset_and_disjoint C t₁.1.2 t₁.1.1).1 _ (List.getElem_mem ha₁)).2.1
          (mem_filter.mp (mem_of_mem_erase hzR)).1
      · simp at hzR
    have hz₂ : t₂.2.2 ∈ t₂.1.2 := by
      rcases (mem_filter.mp ht₂).2.2 with ⟨ha₂, hzS0⟩
      have hzR := (mem_filter.mp hzS0).1
      unfold cdtSrest at hzR; split_ifs at hzR with hne
      · exact ((cdtStages_subset_and_disjoint C t₂.1.2 t₂.1.1).1 _ (List.getElem_mem ha₂)).2.1
          (mem_filter.mp (mem_of_mem_erase hzR)).1
      · simp at hzR
    have hFeq : t₁.1.2 = t₂.1.2 := by rw [← insert_erase hz₁, ← insert_erase hz₂, hF, hz]
    exact Prod.ext (Prod.ext hxeq hFeq) (Prod.ext ha hz)
  have hlhs_S0 : ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - f x) / 2) *
        (((cdtStages C F x).map (fun p_a =>
          ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card)).sum : ℝ)) =
      (∑ t ∈ S0Dom, probAlive p t.1.2) / (2 : ℝ) ^ n := by
    unfold GrossLSICut.expect; simp_rw [mul_div_assoc', ← sum_div]; congr 1; simp_rw [mul_sum]
    rw [sum_comm]
    dsimp [S0Dom]; rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_prod_type]
    rcases hf x with hx1 | hx1
    · have hne : f x ≠ -1 := by rw [hx1]; norm_num
      have h0 : ∀ a : Fin (n + 1), ∑ z : Fin n,
          (if f x = -1 ∧ ∃ (ha : a.val < (cdtStages C F x).length),
            z ∈ (cdtSrest x ((cdtStages C F x)[a.val]'ha)).filter (fun z => f (flipCoord x z) = -1)
            then probAlive p F else 0) = 0 :=
        fun a => sum_eq_zero fun z _ => by simp [hne]
      simp_rw [h0]; simp [hx1]
    · have hpa : ∀ a : Fin (n + 1), ∑ z : Fin n,
          (if f x = -1 ∧ ∃ (ha : a.val < (cdtStages C F x).length),
            z ∈ (cdtSrest x ((cdtStages C F x)[a.val]'ha)).filter (fun z => f (flipCoord x z) = -1)
            then probAlive p F else 0) =
          (if ha : a.val < (cdtStages C F x).length then
            (((cdtSrest x ((cdtStages C F x)[a.val]'ha)).filter
              (fun z => f (flipCoord x z) = -1)).card : ℝ) else 0) * probAlive p F := by
        intro a; by_cases ha : a.val < (cdtStages C F x).length
        · rw [dif_pos ha]
          have hiff : ∀ z : Fin n,
              (f x = -1 ∧ ∃ (ha' : a.val < (cdtStages C F x).length),
                z ∈ (cdtSrest x ((cdtStages C F x)[a.val]'ha')).filter (fun z => f (flipCoord x z) = -1)) ↔
              z ∈ (cdtSrest x ((cdtStages C F x)[a.val]'ha)).filter (fun z => f (flipCoord x z) = -1) :=
            fun z => by simp [hx1, ha]
          simp_rw [hiff, ← sum_filter, sum_const, nsmul_eq_mul]
          have hfeq : univ.filter (fun z : Fin n =>
              z ∈ (cdtSrest x ((cdtStages C F x)[a.val]'ha)).filter (fun z => f (flipCoord x z) = -1)) =
              (cdtSrest x ((cdtStages C F x)[a.val]'ha)).filter (fun z => f (flipCoord x z) = -1) := by ext z; simp
          rw [hfeq]
        · rw [dif_neg ha, zero_mul]; exact sum_eq_zero fun z _ => by simp [ha]
      simp_rw [hpa, ← sum_mul]
      rw [sum_fin_lt_eq_list_map_sum (cdtStages C F x)
        (fun p_a => (((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card : ℝ))
        (cdtStages_length_le C F x)]
      have hcast : ((cdtStages C F x).map fun p_a =>
            (((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card : ℝ)).sum =
          (((cdtStages C F x).map fun p_a =>
            ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card).sum : ℝ) := by
        rw [Nat.cast_list_sum, List.map_map]; rfl
      rw [hcast, hx1]; ring
  have hS0_inj : ∑ t ∈ S0Dom, probAlive p t.1.2 ≤ (p / (1 - p)) * ∑ s ∈ cdtStageCod C, probAlive p s.1.2 := by
    have h1 : ∑ t ∈ S0Dom, probAlive p t.1.2 = (p / (1 - p)) * ∑ t ∈ S0Dom, probAlive p (phi3 t).1.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rcases (mem_filter.mp ht).2.2 with ⟨ha, hzS0⟩
      have hzR := (mem_filter.mp hzS0).1
      have hzF : t.2.2 ∈ t.1.2 := by
        unfold cdtSrest at hzR; split_ifs at hzR with hne
        · exact ((cdtStages_subset_and_disjoint C t.1.2 t.1.1).1 _ (List.getElem_mem ha)).2.1
            (mem_filter.mp (mem_of_mem_erase hzR)).1
        · simp at hzR
      exact cdt_probAlive_erase hp1 t.1.2 t.2.2 hzF
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp0 h1mp.le)
    calc
      ∑ t ∈ S0Dom, probAlive p (phi3 t).1.2
          = ∑ s ∈ S0Dom.image phi3, probAlive p s.1.2 :=
            (Finset.sum_image (f := fun s : StageTuple n => probAlive p s.1.2) hphi3_inj).symm
      _ ≤ ∑ s ∈ cdtStageCod C, probAlive p s.1.2 := by
            refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_)
              (fun s _ _ => probAlive_nonneg hp0 hp1.le _)
            rcases mem_image.mp hs with ⟨t, ht, rfl⟩
            exact hphi3_mem t ht
  rw [hlhs_S0]
  calc
    (∑ t ∈ S0Dom, probAlive p t.1.2) / (2 : ℝ) ^ n
        ≤ ((p / (1 - p)) * ∑ s ∈ cdtStageCod C, probAlive p s.1.2) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hS0_inj (by positivity)
    _ = (p / (1 - p)) * ((∑ s ∈ cdtStageCod C, probAlive p s.1.2) / (2 : ℝ) ^ n) := by ring
    _ ≤ (p / (1 - p)) * (((w - 1 : ℕ) : ℝ) * ∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ))) :=
          mul_le_mul_of_nonneg_left (cdt_stageCod_sum_le C hwidth hp0 hp1.le) (div_nonneg hp0 h1mp.le)
    _ = (((w - 1 : ℕ) : ℝ) * p / (1 - p)) * ∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ)) := by ring

/-- **Injections `Φ₂` & `Φ₃` Combined (Bounding `∑ |G_a|` and `∑ (|S_a| - 1)`)**:
    For every width-`≤ w` signed DNF `C` (`w ≥ 1`) and `p ∈ [0, 1)`:
    `∑ F, probAlive p F * 𝔼_x[1_{f(x) = -1} · (depth_{CDT}(x) - r(x, F))]`
    `≤ (1/2) p I(f) + (2 (w - 1) p / (1 - p)) * ∑ F, probAlive p F * 𝔼_x[1_{f(x) = -1} · r(x, F)]`. -/
lemma cdt_extra_depth_le {n w : ℕ} (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - dnfEval C x) / 2) *
        (((cdt C F x).depth x : ℝ) - ((cdtStages C F x).length : ℝ))) ≤
      (1 / 2 : ℝ) * p * totalInfluence (dnfEval C) +
      (2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
        ∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - dnfEval C x) / 2) * ((cdtStages C F x).length : ℝ)) := by
  let f := dnfEval C
  have hf : IsBoolean f := isBoolean_dnfEval C
  have hpt_decomp : ∀ (F : Finset (Fin n)) (x : Cube n), f x = -1 →
      ((cdt C F x).depth x : ℝ) - ((cdtStages C F x).length : ℝ) =
      (((cdtStages C F x).map (fun p_a => (cdtGstage x p_a).card)).sum : ℝ) +
      (((cdtStages C F x).map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum : ℝ) +
      (((cdtStages C F x).map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card)).sum : ℝ) := by
    intro F x hx
    rw [cdt_depth_eq_stages_sum]
    have hnat : ((cdtStages C F x).map (fun p_a => p_a.2.card)).sum =
        (cdtStages C F x).length +
        ((cdtStages C F x).map (fun p_a => (cdtGstage x p_a).card)).sum +
        ((cdtStages C F x).map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum +
        ((cdtStages C F x).map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card)).sum := by
      have hgen : ∀ (L : List (SignedClause n × Finset (Fin n))),
          (∀ p_a ∈ L, (cdtSstage x p_a).Nonempty) →
          (L.map (fun p_a => p_a.2.card)).sum =
            L.length +
            (L.map (fun p_a => (cdtGstage x p_a).card)).sum +
            (L.map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum +
            (L.map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro hne
            have hhd : (cdtSstage x hd).Nonempty := hne hd (by simp)
            have htl := ih (fun q hq => hne q (by simp [hq]))
            have hV_split : hd.2.card = (cdtGstage x hd).card + (cdtSstage x hd).card := by
              unfold cdtGstage cdtSstage
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
              congr 1; ext z; simp only [mem_union, mem_filter]; tauto
            have hS_split : (cdtSstage x hd).card = 1 + (cdtSrest x hd).card := by
              unfold cdtSrest; rw [dif_pos hhd, card_erase_of_mem (min'_mem _ hhd)]
              have := card_pos.mpr hhd; omega
            have hR_split : (cdtSrest x hd).card =
                ((cdtSrest x hd).filter (fun z => f (flipCoord x z) = 1)).card +
                ((cdtSrest x hd).filter (fun z => f (flipCoord x z) = -1)).card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun z _ h1 h2 => by linarith)]
              congr 1; ext z; simp only [mem_union, mem_filter]
              rcases hf (flipCoord x z) with h | h <;> (simp [h]; exact fun h' _ => h')
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
      exact hgen (cdtStages C F x) (fun p_a hp => (cdtStages_falsified_set C F x hx p_a hp).1)
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_add] at hcast
    linarith
  have hS1 := cdt_s1_le C hp0 hp1.le
  have hG := cdt_g_le C hwidth hp0 hp1
  have hS0 := cdt_s0_le C hwidth hp0 hp1
  have hsum_eq : ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - f x) / 2) * (((cdt C F x).depth x : ℝ) - ((cdtStages C F x).length : ℝ))) =
      (∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - f x) / 2) *
          (((cdtStages C F x).map (fun p_a => (cdtGstage x p_a).card)).sum : ℝ))) +
      (∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - f x) / 2) *
          (((cdtStages C F x).map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = 1)).card)).sum : ℝ))) +
      (∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - f x) / 2) *
          (((cdtStages C F x).map (fun p_a => ((cdtSrest x p_a).filter (fun z => f (flipCoord x z) = -1)).card)).sum : ℝ))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun F _ => ?_
    rw [← mul_add, ← mul_add, ← expect_add, ← expect_add]
    congr 1; refine expect_congr fun x => ?_
    rcases hf x with hx1 | hx1
    · rw [hx1]; ring
    · rw [hpt_decomp F x hx1]; ring
  rw [hsum_eq]
  have hring : (2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
      ∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ)) =
      (((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
        (∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ))) +
      (((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
        (∑ F : Finset (Fin n), probAlive p F *
          expect (fun x => ((1 - f x) / 2) * ((cdtStages C F x).length : ℝ))) := by ring
  linarith

/-- **Canonical-Path Boundary Injection (`fei-xhigh-cuts` Lemma R5-1.2)**:
    For every width-`≤ w` signed DNF `C` (`w ≥ 1`) and `p ∈ [0, 1)`:
    `∑ F, probAlive p F * 𝔼_x[1_{f(x) = -1} · depth_{CDT(f|_{x_{Fᶜ}})}(x)]`
    `≤ (1/2 + (1 + 2 (w - 1) p / (1 - p)) * (1 + p)^{w - 1} / 2) * p * I(f)`. -/
theorem cdt_negDepth_le {n w : ℕ} (hw : 1 ≤ w) (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - dnfEval C x) / 2) * ((cdt C F x).depth x : ℝ)) ≤
      (1 / 2 + (1 + 2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p)) * ((1 + p) ^ (w - 1) / 2)) *
        p * totalInfluence (dnfEval C) := by
  have h1 := cdt_stages_count_le hw C hwidth hp0 hp1.le
  have h2 := cdt_extra_depth_le C hwidth hp0 hp1
  have hsplit : ∑ F : Finset (Fin n), probAlive p F *
      expect (fun x => ((1 - dnfEval C x) / 2) * ((cdt C F x).depth x : ℝ)) =
      (∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - dnfEval C x) / 2) * ((cdtStages C F x).length : ℝ))) +
      (∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - dnfEval C x) / 2) *
          (((cdt C F x).depth x : ℝ) - ((cdtStages C F x).length : ℝ)))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun F _ => ?_
    rw [← mul_add, ← expect_add]; congr 1; refine expect_congr fun x => by ring
  rw [hsplit]
  have hfac_nn : 0 ≤ 1 + 2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p) := by
    have : 0 < 1 - p := by linarith
    positivity
  have hcomb : (1 + 2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
      (∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - dnfEval C x) / 2) * ((cdtStages C F x).length : ℝ))) ≤
      (1 + 2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p)) *
        ((1 / 2 : ℝ) * p * (1 + p) ^ (w - 1) * totalInfluence (dnfEval C)) :=
    mul_le_mul_of_nonneg_left h1 hfac_nn
  linarith

/-- Blending invariance for `cdt` depth:
    `𝔼_z[𝔼_x[1_{f(combine F x z) = -1} · (cdt C F z).depth x]] = 𝔼_x[1_{f(x) = -1} · (cdt C F x).depth x]`. -/
lemma expect_cdt_negDepth_blend {n : ℕ} (C : List (SignedClause n)) (F : Finset (Fin n)) :
    expect (fun z : Cube n =>
      expect (fun x : Cube n =>
        ((1 - restrictSubcube (dnfEval C) F z x) / 2) * ((cdt C F z).depth x : ℝ))) =
      expect (fun x : Cube n => ((1 - dnfEval C x) / 2) * ((cdt C F x).depth x : ℝ)) := by
  have hpt : ∀ z x : Cube n,
      ((1 - restrictSubcube (dnfEval C) F z x) / 2) * ((cdt C F z).depth x : ℝ) =
      ((1 - dnfEval C (fun i => if i ∈ F then x i else z i)) / 2) *
        ((cdt C F (fun i => if i ∈ F then x i else z i)).depth (fun i => if i ∈ F then x i else z i) : ℝ) := by
    intro z x
    have hcdt_eq : cdt C F z = cdt C F (fun i => if i ∈ F then x i else z i) :=
      cdt_congr_compl C F (fun i hiF => by simp [hiF])
    have hdep_eq : (cdt C F z).depth x = (cdt C F z).depth (fun i => if i ∈ F then x i else z i) := by
      clear hcdt_eq
      have hgen : ∀ (T : DTree n), T.Valid Fᶜ →
          T.depth x = T.depth (fun i => if i ∈ F then x i else z i) := by
        intro T hT
        induction T generalizing F with
        | leaf v => rfl
        | branch i lo hi ihlo ihhi =>
            have hiF : i ∈ F := by have := hT.1; rw [mem_compl, not_not] at this; exact this
            dsimp [DTree.depth]; simp only [hiF, ↓reduceIte]
            cases hxi : x i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hlo : lo.Valid (F.erase i)ᶜ := by
                have heq : insert i Fᶜ = (F.erase i)ᶜ := by ext j; simp [mem_compl]
                rw [← heq]; exact hT.2.1
              have h1 := ihlo (F.erase i) hlo
              have hupd : (fun j => if j ∈ F then x j else z j) =
                  Function.update (fun j => if j ∈ F.erase i then x j else z j) i (x i) := by
                ext j; by_cases hji : j = i
                · subst hji; simp [hiF]
                · by_cases hjF : j ∈ F <;> simp [hji, hjF]
              rw [hupd, lo.depth_update_of_mem hT.2.1 (mem_insert_self i Fᶜ), h1]
            · simp only [↓reduceIte]
              have hhi : hi.Valid (F.erase i)ᶜ := by
                have heq : insert i Fᶜ = (F.erase i)ᶜ := by ext j; simp [mem_compl]
                rw [← heq]; exact hT.2.2
              have h1 := ihhi (F.erase i) hhi
              have hupd : (fun j => if j ∈ F then x j else z j) =
                  Function.update (fun j => if j ∈ F.erase i then x j else z j) i (x i) := by
                ext j; by_cases hji : j = i
                · subst hji; simp [hiF]
                · by_cases hjF : j ∈ F <;> simp [hji, hjF]
              rw [hupd, hi.depth_update_of_mem hT.2.2 (mem_insert_self i Fᶜ), h1]
      exact hgen (cdt C F z) (cdt_valid C F z)
    unfold restrictSubcube
    rw [hdep_eq, hcdt_eq]
  simp_rw [hpt]
  exact expect_blend_eq F (fun w => ((1 - dnfEval C w) / 2) * ((cdt C F w).depth w : ℝ))

/-- **100% Uniform Width-`≤ w` Signed DNF FEI (`fei-xhigh-cuts` Theorem R5-1, sharpened to `+ 17`)**:
    For **every** `n : ℕ`, **every** `w ≥ 1`, and **every** width-`≤ w` signed DNF `C`
    (arbitrary overlaps, clause count, occurrences, monotonicity, and `I(f) > 0` — zero external hypotheses!):
    `H(dnfEval C) ≤ ((5 / 2) * Nat.clog 2 (4 * w) + 17) * I(dnfEval C)`. -/
theorem uniform_width_dnf_fei {n w : ℕ} (hw : 1 ≤ w) (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) :
    fourierEntropy (dnfEval C) ≤
      ((5 / 2 : ℝ) * (Nat.clog 2 (4 * w) : ℝ) + 17) * totalInfluence (dnfEval C) := by
  set L := Nat.clog 2 (4 * w)
  set p := (1 / 2 : ℝ) ^ L
  have h4w_le : 4 * w ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) (4 * w)
  have h4w_real : (4 * (w : ℝ)) ≤ (2 : ℝ) ^ L := by exact_mod_cast h4w_le
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le_inv4w : p ≤ 1 / (4 * (w : ℝ)) := by
    dsimp [p]; rw [one_div, inv_pow, one_div]
    exact inv_anti₀ (by positivity) h4w_real
  have hp_le_quarter : p ≤ 1 / 4 := by
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have : 1 / (4 * (w : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hp_le_inv4w.trans this
  have hp_lt_one : p < 1 := by linarith
  -- Step 1: Random-Restriction Entropy Reduction (Theorem R4-1)
  have hr41 := random_restriction_entropy_reduction (isBoolean_dnfEval C) L
  -- Step 2: Bound randomRestrictionEntropy p (dnfEval C) via sharpened Lemma R5-1.1 + Lemma R5-1.2
  set C₁ := 6 + 4 * Real.log 2 + 4 / Real.exp 1
  have hC₁_nn : 0 ≤ C₁ := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    dsimp [C₁]; positivity
  have hrr_le : randomRestrictionEntropy p (dnfEval C) ≤
      C₁ * ∑ F : Finset (Fin n), probAlive p F *
        expect (fun x => ((1 - dnfEval C x) / 2) * ((cdt C F x).depth x : ℝ)) := by
    unfold randomRestrictionEntropy
    rw [mul_sum]
    refine sum_le_sum fun F _ => ?_
    have h1 : expect (fun z : Cube n => fourierEntropy (restrictSubcube (dnfEval C) F z)) ≤
        C₁ * expect (fun x : Cube n => ((1 - dnfEval C x) / 2) * ((cdt C F x).depth x : ℝ)) := by
      rw [← expect_cdt_negDepth_blend C F, ← expect_const_mul]
      refine expect_mono fun z => ?_
      have hev : (cdt C F z).eval = restrictSubcube (dnfEval C) F z := funext (cdt_eval C F z)
      have hdt := dtree_entropy_le_negDepth (cdt_valid C F z)
      rw [hev] at hdt
      exact hdt
    have hmul := mul_le_mul_of_nonneg_left h1 (probAlive_nonneg hp_pos.le hp_lt_one.le F)
    linarith
  have hdep_le := cdt_negDepth_le hw C hwidth hp_pos.le hp_lt_one
  -- Step 3: Clean elementary numeric bounds on C₁ and Lemma R5-1.2's bracket
  -- (1 + p)^(w - 1) ≤ exp(1/4) ≤ 4/3, 2(w-1)p/(1-p) ≤ 2/3 ⇒ bracket ≤ 29/18
  have hwp : ((w - 1 : ℕ) : ℝ) * p ≤ 1 / 4 := by
    have hw_cast : ((w - 1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast Nat.sub_le w 1
    calc
      ((w - 1 : ℕ) : ℝ) * p ≤ (w : ℝ) * (1 / (4 * (w : ℝ))) :=
        mul_le_mul hw_cast hp_le_inv4w hp_pos.le (by positivity)
      _ = 1 / 4 := by
        have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
        field_simp [hw0]
  have h1pp_le : (1 + p) ^ (w - 1) ≤ 4 / 3 := by
    have h1 : (1 + p) ^ (w - 1) ≤ Real.exp (((w - 1 : ℕ) : ℝ) * p) := by
      have hadd : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
      calc
        (1 + p) ^ (w - 1) ≤ (Real.exp p) ^ (w - 1) := pow_le_pow_left₀ (by linarith) hadd _
        _ = Real.exp (((w - 1 : ℕ) : ℝ) * p) := by rw [← Real.exp_nat_mul]
    have h2 : Real.exp (((w - 1 : ℕ) : ℝ) * p) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hwp
    have h3 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hneg := Real.add_one_le_exp (-(1 / 4 : ℝ))
      have hinv : Real.exp (-(1 / 4 : ℝ)) = (Real.exp (1 / 4 : ℝ))⁻¹ := Real.exp_neg (1 / 4)
      rw [hinv] at hneg
      have hneg' : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by linarith
      have hexp_pos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hexp_pos] at hneg'
      linarith
    exact h1.trans (h2.trans h3)
  have hfrac_le : 2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p) ≤ 2 / 3 := by
    have h1mp : 3 / 4 ≤ 1 - p := by linarith
    rw [div_le_iff₀ (by linarith : 0 < 1 - p)]
    linarith
  have hbrack_le : 1 / 2 + (1 + 2 * ((w - 1 : ℕ) : ℝ) * p / (1 - p)) * ((1 + p) ^ (w - 1) / 2) ≤ 29 / 18 := by
    nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + p) (w - 1)]
  have hC₁_le : C₁ ≤ 10.25 := by
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hdiv : 4 / Real.exp 1 ≤ 4 / 2.7182818283 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp.le
    dsimp [C₁]; linarith
  have h2Lp : (2 : ℝ) ^ L * p = 1 := by
    dsimp [p]; rw [← mul_pow]; norm_num
  have htail_le : (2 : ℝ) ^ L * randomRestrictionEntropy p (dnfEval C) ≤
      17 * totalInfluence (dnfEval C) := by
    have h1 : randomRestrictionEntropy p (dnfEval C) ≤
        C₁ * ((29 / 18 : ℝ) * p * totalInfluence (dnfEval C)) := by
      refine hrr_le.trans (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
      refine hdep_le.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbrack_le hp_pos.le) (totalInfluence_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L)
    have hrhs_eq : (2 : ℝ) ^ L * (C₁ * ((29 / 18 : ℝ) * p * totalInfluence (dnfEval C))) =
        (C₁ * (29 / 18 : ℝ)) * totalInfluence (dnfEval C) := by
      calc
        (2 : ℝ) ^ L * (C₁ * ((29 / 18 : ℝ) * p * totalInfluence (dnfEval C)))
            = ((2 : ℝ) ^ L * p) * ((C₁ * (29 / 18 : ℝ)) * totalInfluence (dnfEval C)) := by ring
        _ = (C₁ * (29 / 18 : ℝ)) * totalInfluence (dnfEval C) := by rw [h2Lp, one_mul]
    rw [hrhs_eq] at hmul
    have h17 : C₁ * (29 / 18 : ℝ) ≤ 17 := by linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right h17 (totalInfluence_nonneg _))
  linarith

/-- **Corollary (`Theorem R5-1` for Signed CNFs)**:
    Every width-`≤ w` signed CNF `-dnfEval C` satisfies the exact same uniform bound. -/
theorem uniform_width_cnf_fei {n w : ℕ} (hw : 1 ≤ w) (C : List (SignedClause n))
    (hwidth : ∀ c ∈ C, c.vars.card ≤ w) :
    fourierEntropy (fun x => -dnfEval C x) ≤
      ((5 / 2 : ℝ) * (Nat.clog 2 (4 * w) : ℝ) + 17) * totalInfluence (fun x => -dnfEval C x) := by
  have hH : fourierEntropy (fun x => -dnfEval C x) = fourierEntropy (dnfEval C) := by
    unfold fourierEntropy
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_neg, neg_sq]
  have hI : totalInfluence (fun x => -dnfEval C x) = totalInfluence (dnfEval C) := by
    rw [totalInfluence_eq_sum_card_mul_sq, totalInfluence_eq_sum_card_mul_sq]
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_neg, neg_sq]
  rw [hH, hI]
  exact uniform_width_dnf_fei hw C hwidth

/-- Certificate complexity bound `HasCertBound f b w`: every input `x` with `f x = b` admits a
    certificate `U ⊆ Fin n` of size `≤ w` fixing `f` to `b`. -/
def HasCertBound {n : ℕ} (f : Cube n → ℝ) (b : ℝ) (w : ℕ) : Prop :=
  ∀ x : Cube n, f x = b →
    ∃ U : Finset (Fin n), U.card ≤ w ∧ ∀ y : Cube n, (∀ i ∈ U, y i = x i) → f y = b

/-- **General Certificate-Complexity FEI (`fei-xhigh-cuts` Theorem R5-1)**:
    For EVERY Boolean `f : Cube n → ℝ` with `min(C₀(f), C₁(f)) ≤ w` (`w ≥ 1`),
    `H(f) ≤ ((5 / 2) * Nat.clog 2 (4 * w) + 17) * I(f)` (hence `≤ ((5 / 2) * Nat.clog 2 (4 * w) + 30) * I(f)`). -/
theorem certificate_complexity_fei {n w : ℕ} (hw : 1 ≤ w) {f : Cube n → ℝ} (hf : IsBoolean f)
    (hcert : HasCertBound f 1 w ∨ HasCertBound f (-1) w) :
    fourierEntropy f ≤
      ((5 / 2 : ℝ) * (Nat.clog 2 (4 * w) : ℝ) + 17) * totalInfluence f := by
  have hpos_case : ∀ (g : Cube n → ℝ), IsBoolean g → HasCertBound g 1 w →
      fourierEntropy g ≤ ((5 / 2 : ℝ) * (Nat.clog 2 (4 * w) : ℝ) + 17) * totalInfluence g := by
    intro g hg hc1
    -- Construct the width-≤ w signed DNF C of one certificate clause per x with g x = 1
    let ones : List (Cube n) := (univ.filter (fun x : Cube n => g x = 1)).toList
    let mkClause (x : Cube n) : SignedClause n :=
      if hx : g x = 1 then ⟨Classical.choose (hc1 x hx), x⟩ else ⟨∅, x⟩
    let C : List (SignedClause n) := ones.map mkClause
    have hwidth : ∀ c ∈ C, c.vars.card ≤ w := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
      have hx1 : g x = 1 := (mem_filter.mp (mem_toList.mp hx)).2
      dsimp [mkClause]; rw [dif_pos hx1]
      exact (Classical.choose_spec (hc1 x hx1)).1
    have heval : dnfEval C = g := by
      ext y; unfold dnfEval
      rcases hg y with hy1 | hy1
      · rw [hy1, if_pos]
        refine ⟨mkClause y, List.mem_map.mpr ⟨y, mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hy1⟩), rfl⟩, ?_⟩
        dsimp [mkClause]; rw [dif_pos hy1]; simp [SignedClause.holds]
      · rw [hy1, if_neg]
        rintro ⟨c, hcC, hch⟩
        rcases List.mem_map.mp hcC with ⟨x, hx, rfl⟩
        have hx1 : g x = 1 := (mem_filter.mp (mem_toList.mp hx)).2
        dsimp [mkClause] at hch; rw [dif_pos hx1] at hch
        simp only [SignedClause.holds, decide_eq_true_eq] at hch
        have hgy1 := (Classical.choose_spec (hc1 x hx1)).2 y hch
        linarith
    rw [← heval]
    exact uniform_width_dnf_fei hw C hwidth
  rcases hcert with hc1 | hc0
  · exact hpos_case f hf hc1
  · have hneg_bool : IsBoolean (fun x => -f x) := fun x => by rcases hf x with h | h <;> simp [h]
    have hneg_cert : HasCertBound (fun x => -f x) 1 w := by
      intro x hx
      obtain ⟨U, hUw, hU⟩ := hc0 x (by linarith)
      exact ⟨U, hUw, fun y hy => by dsimp only; rw [hU y hy]; norm_num⟩
    have hres := hpos_case (fun x => -f x) hneg_bool hneg_cert
    have hH : fourierEntropy (fun x => -f x) = fourierEntropy f := by
      unfold fourierEntropy; refine sum_congr rfl fun S _ => by rw [fourierCoeff_neg, neg_sq]
    have hI : totalInfluence (fun x => -f x) = totalInfluence f := by
      rw [totalInfluence_eq_sum_card_mul_sq, totalInfluence_eq_sum_card_mul_sq]
      refine sum_congr rfl fun S _ => by rw [fourierCoeff_neg, neg_sq]
    rw [hH, hI] at hres
    exact hres

/-! ## Axiom Verification -/
#print axioms Standalone.UniformWidthDNFFEI.f2_anf_schwartz_zippel
#print axioms Standalone.UniformWidthDNFFEI.fourierEntropy_le_sum_binEntropy
#print axioms Standalone.UniformWidthDNFFEI.f2_poly_fei_mixed
#print axioms Standalone.UniformWidthDNFFEI.f2_poly_fei_deg
#print axioms Standalone.UniformWidthDNFFEI.f2_quadratic_fei
#print axioms Standalone.UniformWidthDNFFEI.f2_cubic_fei
#print axioms Standalone.UniformWidthDNFFEI.dtree_entropy_le_negDepth
#print axioms Standalone.UniformWidthDNFFEI.cdt_negDepth_le
#print axioms Standalone.UniformWidthDNFFEI.uniform_width_dnf_fei
#print axioms Standalone.UniformWidthDNFFEI.uniform_width_cnf_fei
#print axioms Standalone.UniformWidthDNFFEI.certificate_complexity_fei

end Standalone.UniformWidthDNFFEI
