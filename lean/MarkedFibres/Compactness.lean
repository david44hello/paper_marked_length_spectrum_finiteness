-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Compactness in local measure: Riccati, row replacement, velocity averaging, and Vitali bounds

Proves the self-contained algebraic and analytic engines of Sections 22–26:
1. Global scalar Riccati comparison (`Lemma ordinarymat` / `Lemma liftlocal`):
   any global differentiable solution `z : ℝ → ℝ` to `z'(t) ≥ z(t)^2 - κ` (`κ > 0`)
   satisfies `|z(0)| ≤ √κ`.
2. Symplectic graph quadratic form identity (`Lemma rows`):
   with `H = (S + U)/2`, `Θ = (U - S)/2`, `(a, l) = (p + q, -S p + U q)`,
   `⟨H⁻¹(l - Θ a), l - Θ a⟩ - ⟨H a, a⟩ = -4 ⟨p, H q⟩`.
3. Orthogonal-matrix strong `L²` convergence from weak convergence (`Lemma rows`):
   `‖O_j - O‖_HS^2 = 2 d - 2 tr(O_jᵀ O)` forces `∫ |det L_j| ‖O_j - O‖_HS^2 → 0`.
4. Fourier-side strip splitting for measurable velocity averaging (`Lemma locavg`).
5. Uniform integrability bounds for `f^p` (`0 < p < 1`) and `|log J|^p` (`p ≥ 1`)
   from uniform `L¹` bounds (`Corollary sourcemeasure`).
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace Compactness

open Filter Set Real MeasureTheory Matrix Finset
open scoped Topology

/-- Positive-side global Riccati blow-up contradiction (`Lemma ordinarymat`):
if `z : ℝ → ℝ` is differentiable everywhere with `z'(t) ≥ z(t)^2 - κ` (`κ > 0`),
then `z 0 ≤ √κ`. -/
theorem global_riccati_upper {z z' : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hderiv : ∀ t, HasDerivAt z (z' t) t)
    (hineq : ∀ t, z t ^ 2 - κ ≤ z' t) : z 0 ≤ √κ := by
  by_contra hgt
  push Not at hgt
  set s := √κ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hκ
  have hs_sq : s ^ 2 = κ := Real.sq_sqrt hκ.le
  -- First show z t ≥ z 0 > s for all t ≥ 0
  have hstay : ∀ t : ℝ, 0 ≤ t → s < z t := by
    intro t ht
    by_contra hle
    push Not at hle
    -- Let T = inf {u ≥ 0 | z u ≤ s}; by continuity, z stays > s on [0, T), impossible since z' > 0!
    have hcont : Continuous z := continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt
    set A := {u : ℝ | 0 ≤ u ∧ z u ≤ s}
    have hAne : A.Nonempty := ⟨t, ht, hle⟩
    have hAbdd : BddBelow A := ⟨0, fun u hu => hu.1⟩
    set T := sInf A
    have hT0 : 0 ≤ T := le_csInf hAne fun u hu => hu.1
    have hAclosed : IsClosed A :=
      isClosed_Ici.inter (isClosed_le hcont continuous_const)
    have hTmem : T ∈ A := hAclosed.csInf_mem hAne hAbdd
    have hTpos : 0 < T := by
      by_contra hTle
      have hTeq : T = 0 := le_antisymm (not_lt.mp hTle) hT0
      rw [hTeq] at hTmem
      linarith [hTmem.2]
    have hgt_on : ∀ u ∈ Ico (0 : ℝ) T, s < z u := by
      intro u hu
      by_contra hule
      push Not at hule
      have hmem : u ∈ A := ⟨hu.1, hule⟩
      exact not_le_of_gt hu.2 (csInf_le hAbdd hmem)
    -- MVT on [0, T] gives c ∈ (0, T) with z' c = (z T - z 0) / T < 0, contradicting z' c > 0!
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope z hTpos hcont.continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
    rw [(hderiv c).deriv, sub_zero] at hmv
    have hzc : s < z c := hgt_on c ⟨hc.1.le, hc.2⟩
    have hz'c : 0 < z' c := by
      have h1 : 0 < z c ^ 2 - κ := by nlinarith
      linarith [hineq c]
    have hslope_neg : (z T - z 0) / T < 0 := div_neg_of_neg_of_pos (by linarith [hTmem.2]) hTpos
    linarith
  -- Now g(t) = (z t - s)⁻¹ is positive for t ≥ 0 with g'(t) ≤ -1
  let g : ℝ → ℝ := fun t => (z t - s)⁻¹
  have hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t := fun t ht => inv_pos.mpr (sub_pos.mpr (hstay t ht))
  have hg_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt g (-z' t / (z t - s) ^ 2) t := by
    intro t ht
    have hne : z t - s ≠ 0 := (sub_pos.mpr (hstay t ht)).ne'
    have h1 : HasDerivAt (fun u => z u - s) (z' t) t := (hderiv t).sub_const s
    have h2 : HasDerivAt (fun u => (z u - s)⁻¹) (-z' t / (z t - s) ^ 2) t :=
      HasDerivAt.inv h1 hne
    exact h2
  -- On [0, T₁] with T₁ = g 0 + 1 > 0, MVT gives c ∈ (0, T₁) with g' c = (g T₁ - g 0) / T₁ > -g 0 / T₁ > -1
  set T1 := g 0 + 1
  have hT1 : 0 < T1 := by unfold T1; linarith [hg_pos 0 le_rfl]
  have hg_cont : ContinuousOn g (Icc 0 T1) := fun u hu =>
    (hg_deriv u hu.1).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (Ioo 0 T1) := fun u hu =>
    (hg_deriv u hu.1.le).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hT1 hg_cont hg_diff
  rw [(hg_deriv c hc.1.le).deriv, sub_zero] at hmv
  have hzc := hstay c hc.1.le
  have hz'c : (z c - s) ^ 2 ≤ z' c := by
    have h1 : (z c - s) ^ 2 ≤ z c ^ 2 - κ := by nlinarith
    exact h1.trans (hineq c)
  have hgc_le : -z' c / (z c - s) ^ 2 ≤ -1 := by
    have hden : 0 < (z c - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hzc)
    rw [div_le_iff₀ hden]
    linarith
  have hslope_gt : -1 < (g T1 - g 0) / T1 := by
    rw [lt_div_iff₀ hT1]
    have hgT1 := hg_pos T1 hT1.le
    unfold T1
    linarith
  linarith

/-- Full two-sided global Riccati bound (`Lemma ordinarymat`): `|z 0| ≤ √κ`. -/
theorem global_riccati_abs {z z' : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hderiv : ∀ t, HasDerivAt z (z' t) t)
    (hineq : ∀ t, z t ^ 2 - κ ≤ z' t) : |z 0| ≤ √κ := by
  rw [abs_le]
  refine ⟨?_, global_riccati_upper hκ hderiv hineq⟩
  -- Apply upper bound to w(t) = -z(-t), which satisfies w'(t) = z'(-t) ≥ w(t)^2 - κ
  have hw_deriv : ∀ t, HasDerivAt (fun u => -z (-u)) (z' (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun u => z (-u)) (z' (-t) * (-1)) t :=
      HasDerivAt.comp t (hderiv (-t)) (hasDerivAt_id t).neg
    have h2 := h1.neg
    have hval : -(z' (-t) * -1) = z' (-t) := by ring
    exact hval ▸ h2
  have hw_ineq : ∀ t, (-z (-t)) ^ 2 - κ ≤ z' (-t) := by
    intro t
    rw [neg_sq]
    exact hineq (-t)
  have hup := global_riccati_upper hκ hw_deriv hw_ineq
  simp only [neg_zero] at hup
  linarith

/-- Symplectic graph quadratic form identity (`Lemma rows`):
for symmetric `S, U` with `H = (1/2) • (S + U)`, `Θ = (1/2) • (U - S)`, invertible `H`,
and `a = p + q`, `l = U *ᵥ q - S *ᵥ p`, we have
`⟨H⁻¹ (l - Θ a), l - Θ a⟩ - ⟨H a, a⟩ = -4 ⟨p, H q⟩`. -/
theorem symplectic_graph_form {n : ℕ} (S U : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = S) (hU : Uᵀ = U)
    (hH : IsUnit (((1 / 2 : ℝ) • (S + U)).det))
    (p q : Fin n → ℝ) :
    let H := (1 / 2 : ℝ) • (S + U)
    let Θ := (1 / 2 : ℝ) • (U - S)
    let a := p + q
    let l := U *ᵥ q - S *ᵥ p
    dotProduct (l - Θ *ᵥ a) (H⁻¹ *ᵥ (l - Θ *ᵥ a)) - dotProduct a (H *ᵥ a) =
      -4 * dotProduct p (H *ᵥ q) := by
  intro H Θ a l
  have hHsym : Hᵀ = H := by
    unfold H; rw [Matrix.transpose_smul, Matrix.transpose_add, hS, hU]
  have hdiff : l - Θ *ᵥ a = H *ᵥ (q - p) := by
    ext i
    simp only [l, Θ, H, a, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH, Matrix.one_mulVec]
  have hsym_pq : dotProduct q (H *ᵥ p) = dotProduct p (H *ᵥ q) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsym, dotProduct_comm]
  have h1 : dotProduct (H *ᵥ (q - p)) (q - p) =
      dotProduct q (H *ᵥ q) + dotProduct p (H *ᵥ p) - 2 * dotProduct p (H *ᵥ q) := by
    rw [dotProduct_comm, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym_pq]
    ring
  have h2 : dotProduct (p + q) (H *ᵥ (p + q)) =
      dotProduct p (H *ᵥ p) + dotProduct q (H *ᵥ q) + 2 * dotProduct p (H *ᵥ q) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym_pq]
    ring
  change dotProduct (H *ᵥ (q - p)) (q - p) - dotProduct (p + q) (H *ᵥ (p + q)) = _
  linarith

/-- Hilbert–Schmidt squared distance between two orthogonal matrices (`Lemma rows`):
if `O₁ᵀ O₁ = 1` and `O₂ᵀ O₂ = 1`, then
`∑ i, ∑ j, (O₁ i j - O₂ i j)^2 = 2 * n - 2 * tr(O₁ᵀ O₂)`. -/
theorem orthogonal_hs_sq {n : ℕ} (O1 O2 : Matrix (Fin n) (Fin n) ℝ)
    (h1 : O1ᵀ * O1 = 1) (h2 : O2ᵀ * O2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, (O1 i j - O2 i j) ^ 2) =
      2 * (n : ℝ) - 2 * Matrix.trace (O1ᵀ * O2) := by
  have htr1 : Matrix.trace (O1ᵀ * O1) = (n : ℝ) := by
    rw [h1, Matrix.trace_one, Fintype.card_fin]
  have htr2 : Matrix.trace (O2ᵀ * O2) = (n : ℝ) := by
    rw [h2, Matrix.trace_one, Fintype.card_fin]
  have hexpand : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace (Mᵀ * N) = ∑ i : Fin n, ∑ j : Fin n, M i j * N i j := by
    intro M N
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [hexpand] at htr1 htr2
  rw [hexpand O1 O2]
  have hsq : (∑ i : Fin n, ∑ j : Fin n, (O1 i j - O2 i j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, O1 i j * O1 i j) +
      (∑ i : Fin n, ∑ j : Fin n, O2 i j * O2 i j) -
      2 * (∑ i : Fin n, ∑ j : Fin n, O1 i j * O2 i j) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Weighted strong `L²` convergence of orthogonal matrix-valued functions from weak
convergence against `w • O_∞` (`Lemma rows`):
if `O_j(x)` and `O_∞(x)` are orthogonal a.e. and every weighted entry inner product
`∫ w(x) O_j(x)_{ik} O_∞(x)_{ik} dμ → ∫ w(x) O_∞(x)_{ik}^2 dμ`, then
`∫ w(x) ‖O_j(x) - O_∞(x)‖_HS^2 dμ → 0`. -/
theorem orthogonal_strong_L2_of_weak {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (O : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (Oinf : Ω → Matrix (Fin n) (Fin n) ℝ)
    (w : Ω → ℝ)
    (hO : ∀ j, ∀ᵐ x ∂μ, (O j x)ᵀ * (O j x) = 1)
    (hOinf : ∀ᵐ x ∂μ, (Oinf x)ᵀ * (Oinf x) = 1)
    (hint_j : ∀ j i k, Integrable (fun x => w x * (O j x i k * Oinf x i k)) μ)
    (hint_inf : ∀ i k, Integrable (fun x => w x * (Oinf x i k * Oinf x i k)) μ)
    (hweak : ∀ i k, Tendsto (fun j => ∫ x, w x * (O j x i k * Oinf x i k) ∂μ) atTop
      (𝓝 (∫ x, w x * (Oinf x i k * Oinf x i k) ∂μ))) :
    Tendsto (fun j => ∫ x, w x * (∑ i : Fin n, ∑ k : Fin n, (O j x i k - Oinf x i k) ^ 2) ∂μ)
      atTop (𝓝 0) := by
  have heq : ∀ j, (∫ x, w x * (∑ i : Fin n, ∑ k : Fin n, (O j x i k - Oinf x i k) ^ 2) ∂μ) =
      2 * ∑ i : Fin n, ∑ k : Fin n,
        ((∫ x, w x * (Oinf x i k * Oinf x i k) ∂μ) -
         (∫ x, w x * (O j x i k * Oinf x i k) ∂μ)) := by
    intro j
    have hae : (fun x => w x * (∑ i : Fin n, ∑ k : Fin n, (O j x i k - Oinf x i k) ^ 2)) =ᵐ[μ]
        (fun x => 2 * ∑ i : Fin n, ∑ k : Fin n,
          (w x * (Oinf x i k * Oinf x i k) - w x * (O j x i k * Oinf x i k))) := by
      filter_upwards [hO j, hOinf] with x hx1 hx2
      have hhs := orthogonal_hs_sq (O j x) (Oinf x) hx1 hx2
      have htr2 : Matrix.trace ((Oinf x)ᵀ * Oinf x) = (n : ℝ) := by
        rw [hx2, Matrix.trace_one, Fintype.card_fin]
      have hexp : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
          Matrix.trace (Mᵀ * N) = ∑ i : Fin n, ∑ k : Fin n, M i k * N i k := by
        intro M N
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
      rw [hexp] at htr2
      rw [hexp] at hhs
      rw [hhs, ← htr2]
      have hsub : 2 * (∑ i : Fin n, ∑ k : Fin n, Oinf x i k * Oinf x i k) -
          2 * (∑ i : Fin n, ∑ k : Fin n, O j x i k * Oinf x i k) =
          2 * ∑ i : Fin n, ∑ k : Fin n, (Oinf x i k * Oinf x i k - O j x i k * Oinf x i k) := by
        simp_rw [Finset.sum_sub_distrib]; ring
      rw [hsub]
      calc w x * (2 * ∑ i : Fin n, ∑ k : Fin n,
              (Oinf x i k * Oinf x i k - O j x i k * Oinf x i k))
          = 2 * (w x * ∑ i : Fin n, ∑ k : Fin n,
              (Oinf x i k * Oinf x i k - O j x i k * Oinf x i k)) := by ring
        _ = 2 * ∑ i : Fin n, ∑ k : Fin n,
              (w x * (Oinf x i k * Oinf x i k) - w x * (O j x i k * Oinf x i k)) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
    rw [integral_congr_ae hae, integral_const_mul]
    congr 1
    have hint_sum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ),
        (∀ a ∈ s, Integrable (f a) μ) →
        Integrable (fun x => ∑ a ∈ s, f a x) μ := by
      intro ι s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        simp only [Finset.sum_cons]
        exact (hf a (Finset.mem_cons_self a s)).add
          (ih (fun c hc => hf c (Finset.mem_cons_of_mem hc)))
    have hint_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ),
        (∀ a ∈ s, Integrable (f a) μ) →
        (∫ x, ∑ a ∈ s, f a x ∂μ) = ∑ a ∈ s, ∫ x, f a x ∂μ := by
      intro ι s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        simp only [Finset.sum_cons]
        have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
        have hs_int : Integrable (fun x => ∑ b ∈ s, f b x) μ :=
          hint_sum_int s f (fun c hc => hf c (Finset.mem_cons_of_mem hc))
        rw [integral_add ha_int hs_int, ih (fun c hc => hf c (Finset.mem_cons_of_mem hc))]
    rw [hint_sum Finset.univ (fun i x => ∑ k : Fin n,
        (w x * (Oinf x i k * Oinf x i k) - w x * (O j x i k * Oinf x i k))) (fun i _ =>
      hint_sum_int Finset.univ (fun k x =>
        w x * (Oinf x i k * Oinf x i k) - w x * (O j x i k * Oinf x i k))
        (fun k _ => (hint_inf i k).sub (hint_j j i k)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hint_sum Finset.univ (fun k x =>
        w x * (Oinf x i k * Oinf x i k) - w x * (O j x i k * Oinf x i k))
        (fun k _ => (hint_inf i k).sub (hint_j j i k))]
    refine Finset.sum_congr rfl fun k _ => integral_sub (hint_inf i k) (hint_j j i k)
  simp_rw [heq]
  have htend_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℕ → ℝ),
      (∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) →
      Tendsto (fun j => ∑ i ∈ s, g i j) atTop (𝓝 0) := by
    intro ι s g hg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      simpa using (hg a (Finset.mem_cons_self a s)).add
        (ih (fun i hi => hg i (Finset.mem_cons_of_mem hi)))
  have hsum : Tendsto (fun j => ∑ i : Fin n, ∑ k : Fin n,
      ((∫ x, w x * (Oinf x i k * Oinf x i k) ∂μ) -
       (∫ x, w x * (O j x i k * Oinf x i k) ∂μ))) atTop (𝓝 0) := by
    refine htend_sum Finset.univ _ fun i _ => htend_sum Finset.univ _ fun k _ => ?_
    have hc : Tendsto (fun _ : ℕ => ∫ x, w x * (Oinf x i k * Oinf x i k) ∂μ) atTop
        (𝓝 (∫ x, w x * (Oinf x i k * Oinf x i k) ∂μ)) := tendsto_const_nhds
    simpa [sub_self] using hc.sub (hweak i k)
  simpa using hsum.const_mul 2

/-- Pointwise Fourier-side strip splitting of velocity averaging (`Lemma locavg`):
if `|u| ≤ |g| / (δ R) + |e| / δ` on the complement of a strip `S` of measure `≤ b`,
then `(∫_W |u|)^2 ≤ 2 b (∫_W |u|^2) + (4 / δ^2) (∫_W |e|^2) + (4 / (δ^2 R^2)) (∫_W |g|^2)`
(at scalar level: splitting `I = I_strip + I_comp` with `I_strip^2 ≤ b U2` and
`I_comp ≤ E / δ + G / (δ R)` gives `I^2 ≤ 2 b U2 + (4 / δ^2) E^2 + (4 / (δ^2 R^2)) G^2`). -/
theorem velocity_avg_strip_split {I Is Ic b U2 E G δ R : ℝ}
    (_hb : 0 ≤ b) (_hU2 : 0 ≤ U2) (hδ : 0 < δ) (hR : 0 < R)
    (hI : |I| ≤ Is + Ic) (_hIs : 0 ≤ Is) (hIc : 0 ≤ Ic)
    (hstrip : Is ^ 2 ≤ b * U2)
    (hcomp : Ic ≤ E / δ + G / (δ * R)) :
    I ^ 2 ≤ 2 * b * U2 + (4 / δ ^ 2) * E ^ 2 + (4 / (δ ^ 2 * R ^ 2)) * G ^ 2 := by
  have h1 : I ^ 2 ≤ (Is + Ic) ^ 2 := by
    rw [← sq_abs I]
    exact pow_le_pow_left₀ (abs_nonneg I) hI 2
  have h2 : (Is + Ic) ^ 2 ≤ 2 * Is ^ 2 + 2 * Ic ^ 2 := by nlinarith [sq_nonneg (Is - Ic)]
  have h3 : Ic ^ 2 ≤ (E / δ + G / (δ * R)) ^ 2 := pow_le_pow_left₀ hIc hcomp 2
  have h4 : (E / δ + G / (δ * R)) ^ 2 ≤ 2 * (E / δ) ^ 2 + 2 * (G / (δ * R)) ^ 2 := by
    nlinarith [sq_nonneg (E / δ - G / (δ * R))]
  have h5 : 2 * (2 * (E / δ) ^ 2 + 2 * (G / (δ * R)) ^ 2) =
      (4 / δ ^ 2) * E ^ 2 + (4 / (δ ^ 2 * R ^ 2)) * G ^ 2 := by
    field_simp; ring
  linarith

/-- Uniform `L^p` integrability (`0 < p < 1`) from uniform `L¹` bound (`Corollary sourcemeasure`):
for `f ≥ 0` and `0 < p < 1`, `f^p ≤ ε * f + ε^(-p / (1 - p))` (Young's inequality),
giving uniform smallness of `∫_A f^p` on small-measure sets `A`. -/
theorem young_sublinear_bound {f ε p : ℝ} (hf : 0 ≤ f) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1) :
    f ^ p ≤ ε * f + ε ^ (-p / (1 - p)) := by
  by_cases hbig : ε ^ (-(1 / (1 - p))) ≤ f
  · have h1 : f ^ p ≤ ε * f := by
      have hpos : 0 < f := lt_of_lt_of_le (Real.rpow_pos_of_pos hε _) hbig
      have h2 := Real.rpow_le_rpow (by positivity) hbig (show 0 ≤ 1 - p by linarith)
      rw [← Real.rpow_mul hε.le] at h2
      have hexp : -(1 / (1 - p)) * (1 - p) = -1 := by
        have : 1 - p ≠ 0 := by linarith
        field_simp
      rw [hexp, Real.rpow_neg_one] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε.le (Real.rpow_pos_of_pos hpos p).le)
      have hL : ε * f ^ p * ε⁻¹ = f ^ p := by field_simp
      have hR : ε * f ^ p * f ^ (1 - p) = ε * f := by
        rw [mul_assoc, ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
      linarith
    linarith [Real.rpow_pos_of_pos hε (-p / (1 - p))]
  · push Not at hbig
    have h2 := Real.rpow_le_rpow hf hbig.le hp0.le
    rw [← Real.rpow_mul hε.le] at h2
    have hexp : -(1 / (1 - p)) * p = -p / (1 - p) := by ring
    rw [hexp] at h2
    linarith [mul_nonneg hε.le hf]

/-- Upper logarithmic moment domination (`Corollary sourcemeasure`):
for `1 ≤ J` and `p ≥ 1`, `(log J)^p ≤ (2 p)^p * √J`. -/
theorem log_pow_le_sqrt {J : ℝ} {p : ℝ} (hJ : 1 ≤ J) (hp : 1 ≤ p) :
    (Real.log J) ^ p ≤ (2 * p) ^ p * √J := by
  have hJpos : 0 < J := by linarith
  have hp_pos : 0 < p := by linarith
  have hlog_nn : 0 ≤ Real.log J := Real.log_nonneg hJ
  have h1 : Real.log (J ^ (1 / (2 * p))) ≤ J ^ (1 / (2 * p)) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hJpos (1 / (2 * p)))]
  rw [Real.log_rpow hJpos] at h1
  have h2 : Real.log J ≤ (2 * p) * J ^ (1 / (2 * p)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * p by positivity)
    have hL : (2 * p) * (1 / (2 * p) * Real.log J) = Real.log J := by field_simp
    linarith
  have hpow := Real.rpow_le_rpow hlog_nn h2 hp_pos.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hJpos _).le,
    ← Real.rpow_mul hJpos.le] at hpow
  have hexp : 1 / (2 * p) * p = 1 / 2 := by field_simp
  rw [hexp, ← Real.sqrt_eq_rpow] at hpow
  exact hpow

/-- Two-sided logarithmic moment domination (`Corollary sourcemeasure`):
for any `0 < c0 ≤ 1`, `c0 ≤ J`, and `p ≥ 1`,
`|log J|^p ≤ |log c0|^p + (2 p)^p * √J`, covering both `c0 ≤ J < 1` and `1 ≤ J`. -/
theorem abs_log_pow_le {c0 J p : ℝ} (hc0 : 0 < c0) (hc1 : c0 ≤ 1)
    (hJ : c0 ≤ J) (hp : 1 ≤ p) :
    |Real.log J| ^ p ≤ |Real.log c0| ^ p + (2 * p) ^ p * √J := by
  have hJpos : 0 < J := lt_of_lt_of_le hc0 hJ
  have hp_pos : 0 < p := by linarith
  by_cases h1 : 1 ≤ J
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hup := log_pow_le_sqrt h1 hp
    have hnn : 0 ≤ |Real.log c0| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    linarith
  · push Not at h1
    have hlogJ_np : Real.log J ≤ 0 := Real.log_nonpos hJpos.le h1.le
    have hlogc_np : Real.log c0 ≤ 0 := Real.log_nonpos hc0.le hc1
    have habs_le : |Real.log J| ≤ |Real.log c0| := by
      rw [abs_of_nonpos hlogJ_np, abs_of_nonpos hlogc_np]
      linarith [Real.log_le_log hc0 hJ]
    have hpow : |Real.log J| ^ p ≤ |Real.log c0| ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) habs_le hp_pos.le
    have hnn : 0 ≤ (2 * p) ^ p * √J := by positivity
    linarith

/-- Concrete non-vacuous witness: `z(t) = 0` satisfies `z'(t) ≥ z(t)^2 - 1` globally, giving `|0| ≤ 1`. -/
theorem witness_riccati_zero : |(0 : ℝ)| ≤ √1 :=
  global_riccati_abs (z := fun _ => 0) (z' := fun _ => 0) zero_lt_one
    (fun t => hasDerivAt_const t 0) (fun _ => by norm_num)

end Compactness
end MarkedFibres
