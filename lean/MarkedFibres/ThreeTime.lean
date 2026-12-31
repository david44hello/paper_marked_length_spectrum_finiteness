-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Three orbit points and the inverse angular metric (Theorem `threetime`)

Proves the analytic core of Section 20:
1. Elementary singular-value comparison `(√z - 1)^2 ≤ |z - 1|` for `z ≥ 0`.
2. Harmonic-mean lower bound `2 / (p⁻¹ + q⁻¹) ≥ c` when `p, q ≥ c` and `p, q > 0`.
3. Trace sign-splitting: from `∫ ∑ (1 - h_i) ≥ 0`, `∫ ∑ |1 - h_i| ≤ 2 ∫ ∑ (1 - h_i)_+`.
4. Scale optimization `r = min(1, E^(1/6))` yielding the `E^(1/3)` bound for
   `∫ (‖H - I‖_op + e(C⁻¹)^2) dμ` and the Markov tail bound for `{‖C‖_op ≥ 1 + δ}`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace ThreeTime

open Filter Set Real MeasureTheory Finset
open scoped Topology ENNReal

/-- Elementary singular-value comparison: for `z ≥ 0`, `(√z - 1)^2 ≤ |z - 1|`. -/
theorem sqrt_sub_one_sq_le_abs {z : ℝ} (hz : 0 ≤ z) :
    (√z - 1) ^ 2 ≤ |z - 1| := by
  have hs := Real.sqrt_nonneg z
  have hsq : (√z) ^ 2 = z := Real.sq_sqrt hz
  rcases le_total 1 z with h1 | h1
  · have hs1 : 1 ≤ √z := by rw [Real.le_sqrt zero_le_one hz]; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    nlinarith
  · have hs1 : √z ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    nlinarith

/-- Pointwise harmonic-mean lower bound: if `p > 0`, `q > 0`, `c ≤ p`, `c ≤ q`,
then `c ≤ 2 / (p⁻¹ + q⁻¹)`. -/
theorem harmonic_mean_ge {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hcp : c ≤ p) (hcq : c ≤ q) :
    c ≤ 2 / (p⁻¹ + q⁻¹) := by
  have hden : 0 < p⁻¹ + q⁻¹ := add_pos (inv_pos.mpr hp) (inv_pos.mpr hq)
  rw [le_div_iff₀ hden]
  by_cases hc : 0 ≤ c
  · have h1 : c * p⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hp]; exact hcp
    have h2 : c * q⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hq]; exact hcq
    linarith [mul_add c p⁻¹ q⁻¹]
  · push Not at hc
    have : c * (p⁻¹ + q⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le hden.le
    linarith

/-- Pointwise trace identity `|x| = 2 max 0 x - x`. -/
theorem abs_eq_two_posPart_sub (x : ℝ) : |x| = 2 * max 0 x - x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right hx]; ring
  · rw [abs_of_nonpos hx, max_eq_left hx]; ring

/-- Trace sign-splitting: if `∫ ∑_i (1 - h v i) ≥ 0`, then
`∫ ∑_i |1 - h v i| ≤ 2 ∫ ∑_i max 0 (1 - h v i)`. -/
theorem integral_abs_le_two_posPart {V : Type} [MeasurableSpace V] {μ : Measure V}
    {d : ℕ} {h : V → Fin d → ℝ}
    (hint_pos : Integrable (fun v => ∑ i : Fin d, max 0 (1 - h v i)) μ)
    (hint_lin : Integrable (fun v => ∑ i : Fin d, (1 - h v i)) μ)
    (htrace : 0 ≤ ∫ v, (∑ i : Fin d, (1 - h v i)) ∂μ) :
    (∫ v, (∑ i : Fin d, |1 - h v i|) ∂μ) ≤
      2 * ∫ v, (∑ i : Fin d, max 0 (1 - h v i)) ∂μ := by
  have hfun : (fun v => ∑ i : Fin d, |1 - h v i|) =
      fun v => 2 * (∑ i : Fin d, max 0 (1 - h v i)) - ∑ i : Fin d, (1 - h v i) := by
    ext v
    simp_rw [abs_eq_two_posPart_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hfun, integral_sub (hint_pos.const_mul 2) hint_lin, integral_const_mul]
  linarith

/-- Operator-norm plus Hilbert–Schmidt distance controlled by the `L¹` eigenvalue sum:
for `h i ≥ 0`, `max_i |h i - 1| + ∑_i (√(h i) - 1)^2 ≤ 2 ∑_i |1 - h i|`. -/
theorem op_plus_hs_le_two_trace {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ}
    (hh : ∀ i, 0 ≤ h i) :
    (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i => |h i - 1|)) +
      (∑ i : Fin d, (√(h i) - 1) ^ 2) ≤ 2 * ∑ i : Fin d, |1 - h i| := by
  have h1 : (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i => |h i - 1|)) ≤
      ∑ i : Fin d, |1 - h i| := by
    refine Finset.sup'_le _ _ fun i _ => ?_
    rw [abs_sub_comm]
    exact Finset.single_le_sum (f := fun j => |1 - h j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : (∑ i : Fin d, (√(h i) - 1) ^ 2) ≤ ∑ i : Fin d, |1 - h i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_sub_comm]
    exact sqrt_sub_one_sq_le_abs (hh i)
  linarith

/-- Scale optimization in `r ∈ (0, 1]` from Theorem `threetime`:
if `0 ≤ E ≤ d` (with `1 ≤ d`), `A ≥ 0`, and `∀ r ∈ (0, 1], I ≤ A * (√E / r + r^2)`,
then `I ≤ A * (d^(1/6) + 1) * E^(1/3)`. -/
theorem optimize_r_cube_root {I A E d : ℝ} (hA : 0 ≤ A) (hE0 : 0 ≤ E) (hd1 : 1 ≤ d)
    (hEd : E ≤ d)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ 1 → I ≤ A * (√E / r + r ^ 2)) :
    I ≤ A * (d ^ (1 / 6 : ℝ) + 1) * E ^ (1 / 3 : ℝ) := by
  by_cases hEzero : E = 0
  · subst hEzero
    rw [Real.zero_rpow (by norm_num), mul_zero]
    by_contra hpos
    push Not at hpos
    have hApos : 0 < A := by
      by_contra hA0
      have hAeq : A = 0 := le_antisymm (not_lt.mp hA0) hA
      have := hbound 1 zero_lt_one le_rfl
      rw [hAeq, zero_mul] at this
      linarith
    set r := min 1 (√(I / (2 * A)))
    have hr_pos : 0 < r := by
      unfold r
      exact lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hr_sq : r ^ 2 ≤ I / (2 * A) := by
      have h1 : r ≤ √(I / (2 * A)) := min_le_right _ _
      have h2 := mul_self_le_mul_self hr_pos.le h1
      rw [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hb := hbound r hr_pos hr_le1
    rw [Real.sqrt_zero, zero_div, zero_add] at hb
    have hmul : A * r ^ 2 ≤ A * (I / (2 * A)) := mul_le_mul_of_nonneg_left hr_sq hA
    have hsimp : A * (I / (2 * A)) = I / 2 := by field_simp
    linarith
  · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hEzero)
    by_cases hE1 : E ≤ 1
    · set r := E ^ (1 / 6 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hEpos _
      have hr_le1 : r ≤ 1 := Real.rpow_le_one hE0 hE1 (by norm_num)
      have hb := hbound r hr_pos hr_le1
      have hterm1 : √E / r = E ^ (1 / 3 : ℝ) := by
        unfold r
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hEpos]
        norm_num
      have hterm2 : r ^ 2 = E ^ (1 / 3 : ℝ) := by
        unfold r
        rw [← Real.rpow_natCast (E ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hE0]
        norm_num
      rw [hterm1, hterm2] at hb
      have hd_ge1 : (1 : ℝ) ≤ d ^ (1 / 6 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
      have hE13 : 0 ≤ E ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos hEpos _).le
      have hAE : 0 ≤ A * E ^ (1 / 3 : ℝ) := mul_nonneg hA hE13
      have hstep : A * (E ^ (1 / 3 : ℝ) + E ^ (1 / 3 : ℝ)) ≤ A * (d ^ (1 / 6 : ℝ) + 1) * E ^ (1 / 3 : ℝ) := by
        nlinarith
      linarith
    · push Not at hE1
      have hb := hbound 1 zero_lt_one le_rfl
      rw [div_one, one_pow] at hb
      have hsqrt : √E ≤ d ^ (1 / 6 : ℝ) * E ^ (1 / 3 : ℝ) := by
        have h1 : √E = E ^ (1 / 6 : ℝ) * E ^ (1 / 3 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hEpos]
          norm_num
        rw [h1]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hE0 hEd (by norm_num))
          (Real.rpow_pos_of_pos hEpos _).le
      have h1le : (1 : ℝ) ≤ E ^ (1 / 3 : ℝ) := Real.one_le_rpow hE1.le (by norm_num)
      nlinarith

/-- Markov tail measure bound at the end of Theorem `threetime`:
if on `{v | 1 + δ ≤ M v}` we have `1 - (1 + δ)⁻² ≤ G v` with `G ≥ 0`, then
`μ.real {v | 1 + δ ≤ M v} ≤ ((1 + δ)^2 / (δ * (2 + δ))) * ∫ G dμ`. -/
theorem tail_measure_bound {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {M G : V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hG_nn : ∀ᵐ v ∂μ, 0 ≤ G v) (hG_int : Integrable G μ)
    (hm : MeasurableSet {v : V | 1 + δ ≤ M v})
    (hgap : ∀ v, 1 + δ ≤ M v → 1 - (1 + δ)⁻¹ ^ 2 ≤ G v) :
    μ.real {v : V | 1 + δ ≤ M v} ≤ ((1 + δ) ^ 2 / (δ * (2 + δ))) * ∫ v, G v ∂μ := by
  set S := {v : V | 1 + δ ≤ M v}
  set c := 1 - (1 + δ)⁻¹ ^ 2
  have hc_eq : c = δ * (2 + δ) / (1 + δ) ^ 2 := by
    unfold c
    have h1 : (1 + δ : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have h1 : c * μ.real S ≤ ∫ v in S, G v ∂μ := by
    have hfin : μ S ≠ ⊤ := measure_ne_top μ S
    have hle := setIntegral_mono_on (integrableOn_const hfin) hG_int.integrableOn hm hgap
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have h2 : (∫ v in S, G v ∂μ) ≤ ∫ v, G v ∂μ :=
    setIntegral_le_integral hG_int hG_nn
  have h3 : c * μ.real S ≤ ∫ v, G v ∂μ := h1.trans h2
  have hinv : c⁻¹ = (1 + δ) ^ 2 / (δ * (2 + δ)) := by
    rw [hc_eq, inv_div]
  calc μ.real S = c⁻¹ * (c * μ.real S) := by field_simp
    _ ≤ c⁻¹ * ∫ v, G v ∂μ := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc_pos.le)
    _ = ((1 + δ) ^ 2 / (δ * (2 + δ))) * ∫ v, G v ∂μ := by rw [hinv]

/-- Concrete non-vacuous witness for `optimize_r_cube_root`: `I = 1, A = 1, E = 1, d = 3`. -/
theorem witness_cube_root :
    (1 : ℝ) ≤ 1 * ((3 : ℝ) ^ (1 / 6 : ℝ) + 1) * (1 : ℝ) ^ (1 / 3 : ℝ) := by
  apply optimize_r_cube_root (I := 1) (A := 1) (E := 1) (d := 3)
    zero_le_one zero_le_one (by norm_num) (by norm_num)
  intro r hr0 hr1
  rw [Real.sqrt_one, one_mul]
  have h1 : 1 ≤ 1 / r := (one_le_div hr0).mpr hr1
  nlinarith [sq_nonneg r]

end ThreeTime
end MarkedFibres
