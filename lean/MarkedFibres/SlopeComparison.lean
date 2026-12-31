-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Determinant
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Pointwise comparison in terms of slopes (Section 6, equations (eq:slope)–(eq:weighted))

Proves the key slope-to-determinant bridge used throughout Sections 7–15:
1. From `|r_i| ≤ α⁻¹ |tanh(α(t - τ_i))|`, `1 / cosh(α(t - τ_i)) ≤ √(1 - α^2 r_i^2)`.
2. Multiplying over `i : Fin d` with the pointwise determinant bound of Theorem `det` yields
   `∏ c_i ≤ |det C_t| * √(∏ (1 - α^2 r_i^2))` (equation `(eq:gap)`).
3. For `d ≥ 2`, AM–GM yields `√(∏ (1 - α^2 r_i^2)) ≤ 1 - (α^2 / d) ∑ r_i^2`.
4. Integrating with `∫ ∏ c_i ≥ 1` yields the weighted slope bound
   `(α^2 / d) ∫ |det C_t| ∑ r_i^2 ≤ ∫ (|det C_t| - 1)` (equation `(eq:weighted)`).
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace SlopeComparison

open Filter Set Real MeasureTheory Finset
open scoped Topology

/-- Hyperbolic identity `1 - tanh^2(x) = (cosh x)⁻²`. -/
theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith

/-- Pointwise factor comparison: if `|r| ≤ α⁻¹ |tanh(α (t - τ))|` with `α > 0`,
then `(cosh (α (t - τ)))⁻¹ ≤ √(1 - α^2 r^2)` and `0 < 1 - α^2 r^2`. -/
theorem factor_ge_inv_cosh {α t τ r : ℝ} (hα : 0 < α)
    (hr : |r| ≤ α⁻¹ * |Real.tanh (α * (t - τ))|) :
    0 < 1 - α ^ 2 * r ^ 2 ∧ (Real.cosh (α * (t - τ)))⁻¹ ≤ √(1 - α ^ 2 * r ^ 2) := by
  have hmul : α * |r| ≤ |Real.tanh (α * (t - τ))| := by
    have := mul_le_mul_of_nonneg_left hr hα.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
  have hsq : α ^ 2 * r ^ 2 ≤ Real.tanh (α * (t - τ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hα.le (abs_nonneg r)) hmul 2
    rwa [mul_pow, sq_abs, sq_abs] at h1
  have hinv_sq : (Real.cosh (α * (t - τ)) ^ 2)⁻¹ ≤ 1 - α ^ 2 * r ^ 2 := by
    rw [← one_sub_tanh_sq]; linarith
  have hpos_inv : 0 < (Real.cosh (α * (t - τ)) ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _))
  have hpos : 0 < 1 - α ^ 2 * r ^ 2 := lt_of_lt_of_le hpos_inv hinv_sq
  refine ⟨hpos, ?_⟩
  rw [Real.le_sqrt (inv_nonneg.mpr (Real.cosh_pos _).le) hpos.le, inv_pow]
  exact hinv_sq

/-- Equation `(eq:gap)` of Section 6:
from `∏ (c_i * cosh(α(t - τ_i))) ≤ J` and `|r_i| ≤ α⁻¹ |tanh(α(t - τ_i))|`,
we obtain `∏ c_i ≤ J * √(∏ (1 - α^2 r_i^2))`. -/
theorem slope_gap_pointwise {d : ℕ} {α t J : ℝ} {c τ r : Fin d → ℝ}
    (hα : 0 < α) (hJ : 0 ≤ J) (_hc : ∀ i, 0 ≤ c i)
    (hdet : (∏ i : Fin d, c i * Real.cosh (α * (t - τ i))) ≤ J)
    (hr : ∀ i, |r i| ≤ α⁻¹ * |Real.tanh (α * (t - τ i))|) :
    (∏ i : Fin d, c i) ≤ J * √(∏ i : Fin d, (1 - α ^ 2 * r i ^ 2)) := by
  have hfac : ∀ i : Fin d, 0 < 1 - α ^ 2 * r i ^ 2 ∧
      (Real.cosh (α * (t - τ i)))⁻¹ ≤ √(1 - α ^ 2 * r i ^ 2) :=
    fun i => factor_ge_inv_cosh hα (hr i)
  have hprod_cosh_pos : 0 < ∏ i : Fin d, Real.cosh (α * (t - τ i)) :=
    Finset.prod_pos fun i _ => Real.cosh_pos _
  have hprod_split : (∏ i : Fin d, c i) * (∏ i : Fin d, Real.cosh (α * (t - τ i))) ≤ J := by
    rwa [← Finset.prod_mul_distrib]
  have hprod_inv : (∏ i : Fin d, (Real.cosh (α * (t - τ i)))⁻¹) ≤
      ∏ i : Fin d, √(1 - α ^ 2 * r i ^ 2) := by
    have hgen : ∀ S : Finset (Fin d),
        (∏ i ∈ S, (Real.cosh (α * (t - τ i)))⁻¹) ≤ ∏ i ∈ S, √(1 - α ^ 2 * r i ^ 2) := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac a).2 ih
          (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Real.cosh_pos _).le)
          (Real.sqrt_nonneg _)
    exact hgen Finset.univ
  have hsqrt_prod : (∏ i : Fin d, √(1 - α ^ 2 * r i ^ 2)) =
      √(∏ i : Fin d, (1 - α ^ 2 * r i ^ 2)) := by
    have hgen : ∀ S : Finset (Fin d),
        (∏ i ∈ S, √(1 - α ^ 2 * r i ^ 2)) = √(∏ i ∈ S, (1 - α ^ 2 * r i ^ 2)) := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          Real.sqrt_mul (hfac a).1.le]
    exact hgen Finset.univ
  rw [hsqrt_prod] at hprod_inv
  have hle_inv : (∏ i : Fin d, c i) ≤ J * (∏ i : Fin d, (Real.cosh (α * (t - τ i)))⁻¹) := by
    rw [Finset.prod_inv_distrib]
    have hmul := mul_le_mul_of_nonneg_right hprod_split (inv_nonneg.mpr hprod_cosh_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hprod_cosh_pos.ne', mul_one] at hmul
  exact hle_inv.trans (mul_le_mul_of_nonneg_left hprod_inv hJ)

/-- AM–GM determinant-to-trace inequality for `d ≥ 2`:
if `∀ i, 0 ≤ x i ∧ x i ≤ 1`, then `√(∏ (1 - x i)) ≤ 1 - (∑ x i) / d`. -/
theorem sqrt_prod_one_sub_le {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    √(∏ i : Fin d, (1 - x i)) ≤ 1 - (∑ i : Fin d, x i) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  set m := (∑ i : Fin d, x i) / (d : ℝ)
  have hm0 : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ => hx0 i) hd_pos.le
  have hm1 : m ≤ 1 := by
    unfold m
    rw [div_le_one hd_pos]
    calc (∑ i : Fin d, x i) ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hx1 i
      _ = (d : ℝ) := by simp
  -- Use elementary log / exp AM-GM: 1 - x_i ≤ exp(-x_i), wait: even sharper,
  -- (1 - x_i) / (1 - m) ≤ exp((m - x_i) / (1 - m)) when m < 1, giving ∏ (1 - x_i) ≤ (1 - m)^d!
  have hprod_le : (∏ i : Fin d, (1 - x i)) ≤ (1 - m) ^ d := by
    by_cases hm_eq : m = 1
    · -- Then ∑ x_i = d with each x_i ≤ 1, so every x_i = 1, hence LHS = 0 = RHS
      have hall : ∀ i : Fin d, x i = 1 := by
        have hsum : (∑ i : Fin d, (1 - x i)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          have : (∑ i : Fin d, x i) = (d : ℝ) := by
            unfold m at hm_eq; exact (div_eq_one_iff_eq hd_pos.ne').mp hm_eq
          linarith
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hx1 j))).mp
          hsum i (Finset.mem_univ i)
        linarith
      rw [hm_eq, sub_self, zero_pow (by omega)]
      have : ∏ i : Fin d, (1 - x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp [hall])
      rw [this]
    · have h1m_pos : 0 < 1 - m := sub_pos.mpr (lt_of_le_of_ne hm1 hm_eq)
      -- Each (1 - x i) / (1 - m) = 1 + (m - x i) / (1 - m) ≤ exp((m - x i) / (1 - m))
      have hterm : ∀ i : Fin d, (1 - x i) / (1 - m) ≤ Real.exp ((m - x i) / (1 - m)) := by
        intro i
        have hrew : (1 - x i) / (1 - m) = (m - x i) / (1 - m) + 1 := by
          field_simp; ring
        rw [hrew]
        exact Real.add_one_le_exp _
      have hprod_div : (∏ i : Fin d, (1 - x i) / (1 - m)) ≤
          ∏ i : Fin d, Real.exp ((m - x i) / (1 - m)) := by
        have hgen : ∀ S : Finset (Fin d),
            (∏ i ∈ S, (1 - x i) / (1 - m)) ≤ ∏ i ∈ S, Real.exp ((m - x i) / (1 - m)) := by
          intro S
          classical
          induction S using Finset.induction with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hterm a) ih
              (Finset.prod_nonneg fun j _ => div_nonneg (sub_nonneg.mpr (hx1 j)) h1m_pos.le)
              (Real.exp_pos _).le
        exact hgen Finset.univ
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum] at hprod_div
      have hsum_zero : (∑ i : Fin d, (m - x i) / (1 - m)) = 0 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        unfold m
        have hcancel : (d : ℝ) * ((∑ i : Fin d, x i) / (d : ℝ)) = ∑ i : Fin d, x i := by
          field_simp
        rw [hcancel, sub_self, zero_div]
      rw [hsum_zero, Real.exp_zero, div_le_one (pow_pos h1m_pos d)] at hprod_div
      exact hprod_div
  -- Since 0 ≤ 1 - m ≤ 1 and d ≥ 2, (1 - m)^d ≤ (1 - m)^2!
  have hpow2 : (1 - m) ^ d ≤ (1 - m) ^ 2 :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hm1) (by linarith) hd
  have hle2 : (∏ i : Fin d, (1 - x i)) ≤ (1 - m) ^ 2 := hprod_le.trans hpow2
  rw [Real.sqrt_le_left (sub_nonneg.mpr hm1)]
  exact hle2

/-- Equation `(eq:weighted)` of Section 6:
from `∫ ∏ c_i ≥ 1` and `∏ c_i ≤ J √(∏ (1 - α^2 r_i^2))`, for `d ≥ 2` we obtain
`(α^2 / d) ∫ J (∑ r_i^2) ≤ ∫ (J - 1)`. -/
theorem weighted_slope_integral {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    {J prodC : V → ℝ} {r : V → Fin d → ℝ}
    (hJ : ∀ᵐ v ∂μ, 0 ≤ J v)
    (hr : ∀ᵐ v ∂μ, ∀ i, α ^ 2 * r v i ^ 2 ≤ 1)
    (hgap : ∀ᵐ v ∂μ, prodC v ≤ J v * √(∏ i : Fin d, (1 - α ^ 2 * r v i ^ 2)))
    (hmean : 1 ≤ ∫ v, prodC v ∂μ)
    (hintJ : Integrable J μ) (hintP : Integrable prodC μ)
    (hintT : Integrable (fun v => J v * ∑ i : Fin d, r v i ^ 2) μ) :
    (α ^ 2 / (d : ℝ)) * (∫ v, J v * (∑ i : Fin d, r v i ^ 2) ∂μ) ≤ ∫ v, (J v - 1) ∂μ := by
  have hpt : (fun v => (α ^ 2 / (d : ℝ)) * (J v * ∑ i : Fin d, r v i ^ 2)) ≤ᵐ[μ]
      fun v => J v - prodC v := by
    filter_upwards [hJ, hr, hgap] with v hJv hrv hgv
    have ham := sqrt_prod_one_sub_le hd (x := fun i => α ^ 2 * r v i ^ 2)
      (fun i => by positivity) hrv
    have hsum : (∑ i : Fin d, α ^ 2 * r v i ^ 2) = α ^ 2 * ∑ i : Fin d, r v i ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hsum] at ham
    have hmul := mul_le_mul_of_nonneg_left ham hJv
    have hrew : J v * (1 - α ^ 2 * (∑ i : Fin d, r v i ^ 2) / (d : ℝ)) =
        J v - (α ^ 2 / (d : ℝ)) * (J v * ∑ i : Fin d, r v i ^ 2) := by ring
    linarith
  have hle := integral_mono_ae (hintT.const_mul _) (hintJ.sub hintP) hpt
  rw [integral_const_mul] at hle
  have hsub : (∫ v, (J - prodC) v ∂μ) = (∫ v, J v ∂μ) - ∫ v, prodC v ∂μ :=
    integral_sub hintJ hintP
  rw [hsub] at hle
  rw [integral_sub hintJ (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  linarith

/-- Non-vacuous witness: `d = 3`, `x = (1/4, 1/4, 1/4)` satisfies `√((3/4)^3) ≤ 3/4`. -/
theorem witness_amgm_d3 :
    √(∏ _i : Fin 3, (1 - (1 / 4 : ℝ))) ≤ 1 - (∑ _i : Fin 3, (1 / 4 : ℝ)) / (3 : ℝ) :=
  sqrt_prod_one_sub_le (d := 3) (by omega) (fun _ => by norm_num) (fun _ => by norm_num)

end SlopeComparison
end MarkedFibres
