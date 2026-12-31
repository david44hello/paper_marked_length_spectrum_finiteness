-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform small-diameter rigidity in explicit curvature ranges (Theorem `small`)

Proves the spectral-gap mode inequalities, the two explicit curvature ranges
(`κ ≤ 1 + 2√2` for all `d ≥ 3`, and `κ ≤ 67/10` for `d = 3`), the blow-up
contradiction establishing the fibrewise weighted bound `∫ J √det(I - T^2) ≤ 1`,
and isometric rigidity via Theorem `det`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace SmallRange

open Filter Set Real MeasureTheory

/-- First odd spherical harmonic eigenvalue above degree 1: `λ = 3 (d + 2)`. -/
def lam (d : ℕ) : ℝ := 3 * ((d : ℝ) + 2)

/-- Mode ratio constant `b = ((d - 1) λ + d) / (λ - d)`. -/
def bConst (d : ℕ) : ℝ := (((d : ℝ) - 1) * lam d + (d : ℝ)) / (lam d - (d : ℝ))

/-- Midpoint curvature `c = (κ + 1) / 2`. -/
def cMid (κ : ℝ) : ℝ := (κ + 1) / 2

/-- Half-spread of curvature `h₀ = (κ - 1) / 2`. -/
def hHalf (κ : ℝ) : ℝ := (κ - 1) / 2

/-- The range objective `h₀ √(b z) - c z` from equation (eq:range) of Theorem `small`. -/
def rangeObj (d : ℕ) (κ z : ℝ) : ℝ :=
  hHalf κ * √(bConst d * z) - cMid κ * z

/-- Condition (eq:range) of Theorem `small`. -/
def InRange (d : ℕ) (κ : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → z ≤ 1 / (lam d - 1) → rangeObj d κ z < 1

theorem lam_sub_d_pos (d : ℕ) : 0 < lam d - (d : ℝ) := by
  unfold lam; linarith

theorem lam_sub_one_pos (d : ℕ) : 0 < lam d - 1 := by
  unfold lam; linarith

theorem bConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < bConst d := by
  unfold bConst lam
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hnum : 0 < ((d : ℝ) - 1) * (3 * ((d : ℝ) + 2)) + (d : ℝ) := by nlinarith
  have hden : 0 < 3 * ((d : ℝ) + 2) - (d : ℝ) := by linarith
  exact div_pos hnum hden

theorem bConst_div_lam_sub_one_lt_half (d : ℕ) : bConst d / (lam d - 1) < 1 / 2 := by
  unfold bConst lam
  have hden1 : (0 : ℝ) < 3 * ((d : ℝ) + 2) - (d : ℝ) := by linarith
  have hden2 : (0 : ℝ) < 3 * ((d : ℝ) + 2) - 1 := by linarith
  rw [div_div, div_lt_div_iff₀ (mul_pos hden1 hden2) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- Condition (eq:range) holds for all `d ≥ 3` whenever `1 ≤ κ ≤ 1 + 2 √2`. -/
theorem inRange_all_dim {d : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hk1 : 1 ≤ κ)
    (hk2 : κ ≤ 1 + 2 * √2) : InRange d κ := by
  intro z hz0 hz1
  unfold rangeObj hHalf cMid
  have hbpos : 0 < bConst d := bConst_pos (by omega)
  have hbz_lt : bConst d * z < 1 / 2 := by
    calc bConst d * z ≤ bConst d * (1 / (lam d - 1)) :=
          mul_le_mul_of_nonneg_left hz1 hbpos.le
      _ = bConst d / (lam d - 1) := by ring
      _ < 1 / 2 := bConst_div_lam_sub_one_lt_half d
  have hsqrt : √(bConst d * z) < √(1 / 2) :=
    Real.sqrt_lt_sqrt (mul_nonneg hbpos.le hz0) hbz_lt
  have hh0 : 0 ≤ (κ - 1) / 2 := by linarith
  have hh1 : (κ - 1) / 2 ≤ √2 := by linarith
  have hprod : (κ - 1) / 2 * √(bConst d * z) < 1 := by
    calc (κ - 1) / 2 * √(bConst d * z)
        ≤ √2 * √(bConst d * z) := mul_le_mul_of_nonneg_right hh1 (Real.sqrt_nonneg _)
      _ < √2 * √(1 / 2) := mul_lt_mul_of_pos_left hsqrt (Real.sqrt_pos.mpr (by norm_num))
      _ = √(2 * (1 / 2)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = 1 := by norm_num
  have hcz : 0 ≤ (κ + 1) / 2 * z := by positivity
  linarith

theorem lam_three : lam 3 = 15 := by unfold lam; norm_num
theorem bConst_three : bConst 3 = 11 / 4 := by unfold bConst lam; norm_num

/-- Condition (eq:range) holds in ambient dimension 4 (`d = 3`) for all `1 ≤ κ ≤ 67/10`. -/
theorem inRange_dim_four {κ : ℝ} (_hk1 : 1 ≤ κ) (hk2 : κ ≤ 67 / 10) : InRange 3 κ := by
  intro z hz0 hz1
  rw [lam_three] at hz1
  unfold rangeObj hHalf cMid
  rw [bConst_three]
  have hsqrt_ge : z ≤ √(11 / 4 * z) := by
    rw [Real.le_sqrt hz0 (by positivity)]
    nlinarith
  -- Monotonicity in κ: since √(11/4 * z) ≥ z, the objective increases with κ
  have hmono : (κ - 1) / 2 * √(11 / 4 * z) - (κ + 1) / 2 * z ≤
      (67 / 10 - 1) / 2 * √(11 / 4 * z) - (67 / 10 + 1) / 2 * z := by
    have hdiff : ((67 / 10 - 1) / 2 * √(11 / 4 * z) - (67 / 10 + 1) / 2 * z) -
        ((κ - 1) / 2 * √(11 / 4 * z) - (κ + 1) / 2 * z) =
        ((67 / 10 - κ) / 2) * (√(11 / 4 * z) - z) := by ring
    have : 0 ≤ ((67 / 10 - κ) / 2) * (√(11 / 4 * z) - z) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  refine hmono.trans_lt ?_
  -- Set t = √z ∈ [0, √(1/14)]
  set t := √z
  set t0 := √(1 / 14 : ℝ)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg z
  have ht_le : t ≤ t0 := Real.sqrt_le_sqrt (by linarith : z ≤ 1 / 14)
  have ht_sq : t ^ 2 = z := Real.sq_sqrt hz0
  have ht0_sq : t0 ^ 2 = 1 / 14 := Real.sq_sqrt (by norm_num)
  have hrew : √(11 / 4 * z) = √(11 / 4) * t := Real.sqrt_mul (by norm_num) z
  rw [hrew, ← ht_sq]
  -- Show f(t) ≤ f(t0) using f(t0) - f(t) = (t0 - t) * (57/20 * √(11/4) - 77/20 * (t0 + t)) ≥ 0
  have hslope : (77 / 20 : ℝ) * (t0 + t) ≤ (57 / 20 : ℝ) * √(11 / 4) := by
    have h1 : (77 / 20 : ℝ) * (t0 + t) ≤ (77 / 10 : ℝ) * t0 := by linarith
    refine h1.trans ?_
    have hsq : ((77 / 10 : ℝ) * t0) ^ 2 ≤ ((57 / 20 : ℝ) * √(11 / 4)) ^ 2 := by
      have : ((77 / 10 : ℝ) * t0) ^ 2 = (77 / 10 : ℝ) ^ 2 * t0 ^ 2 := by ring
      have h2 : ((57 / 20 : ℝ) * √(11 / 4)) ^ 2 = (57 / 20 : ℝ) ^ 2 * (√(11 / 4)) ^ 2 := by ring
      rw [this, h2, ht0_sq, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (11 / 4 : ℝ), Real.sqrt_nonneg (1 / 14 : ℝ)]
  have hft_le : (67 / 10 - 1) / 2 * (√(11 / 4) * t) - (67 / 10 + 1) / 2 * t ^ 2 ≤
      (67 / 10 - 1) / 2 * (√(11 / 4) * t0) - (67 / 10 + 1) / 2 * t0 ^ 2 := by
    have hdiff : ((67 / 10 - 1) / 2 * (√(11 / 4) * t0) - (67 / 10 + 1) / 2 * t0 ^ 2) -
        ((67 / 10 - 1) / 2 * (√(11 / 4) * t) - (67 / 10 + 1) / 2 * t ^ 2) =
        (t0 - t) * ((57 / 20 : ℝ) * √(11 / 4) - (77 / 20 : ℝ) * (t0 + t)) := by ring
    nlinarith
  refine hft_le.trans_lt ?_
  rw [ht0_sq]
  -- Need (57/20) * √(11/4) * √(1/14) - 77/280 < 1, i.e., 57/20 * √(11/56) < 357/280 = 51/40
  have hprod_lt : (57 / 20 : ℝ) * (√(11 / 4) * t0) < 51 / 40 := by
    have hsq : ((57 / 20 : ℝ) * (√(11 / 4) * t0)) ^ 2 < (51 / 40 : ℝ) ^ 2 := by
      have : ((57 / 20 : ℝ) * (√(11 / 4) * t0)) ^ 2 =
          (57 / 20 : ℝ) ^ 2 * (√(11 / 4)) ^ 2 * t0 ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num), ht0_sq]
      norm_num
    nlinarith [Real.sqrt_nonneg (11 / 4 : ℝ), Real.sqrt_nonneg (1 / 14 : ℝ)]
  linarith

/-- Mode-by-mode spherical harmonic inequality 1:
`(d - 1) ν + d ≤ b(d) (ν - d)` for every eigenvalue `ν ≥ λ(d)`. -/
theorem mode_displacement_le {d : ℕ} {ν : ℝ} (hν : lam d ≤ ν) :
    ((d : ℝ) - 1) * ν + (d : ℝ) ≤ bConst d * (ν - (d : ℝ)) := by
  unfold bConst
  have hden := lam_sub_d_pos d
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have hid : (((d : ℝ) - 1) * lam d + (d : ℝ)) * (ν - (d : ℝ)) -
      (((d : ℝ) - 1) * ν + (d : ℝ)) * (lam d - (d : ℝ)) =
      (d : ℝ) ^ 2 * (ν - lam d) := by ring
  nlinarith [sq_nonneg (d : ℝ)]

/-- Mode-by-mode Bochner energy inequality:
`ν^2 - (d + 1) ν + d ≥ (λ(d) - 1) (ν - d)` for every eigenvalue `ν ≥ λ(d)`. -/
theorem mode_hessian_ge {d : ℕ} {ν : ℝ} (hν : lam d ≤ ν) :
    (lam d - 1) * (ν - (d : ℝ)) ≤ ν ^ 2 - ((d : ℝ) + 1) * ν + (d : ℝ) := by
  have h1 : (d : ℝ) ≤ ν := by linarith [lam_sub_d_pos d]
  nlinarith

/-- The blow-up spectral contradiction of Theorem `small`:
under `InRange d κ`, no sequence can simultaneously have `m ∈ [0, 1]`, `Q > 0`,
`(λ - 1) Q ≤ m`, and `m + 2(1 - m)/d ≤ -c Q + h₀ √(m b Q)`. -/
theorem spectral_contradiction {d : ℕ} (hd : 3 ≤ d) {κ m Q : ℝ}
    (hrange : InRange d κ) (_hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hQ : 0 < Q)
    (henergy : (lam d - 1) * Q ≤ m)
    (hlim : m + 2 * (1 - m) / (d : ℝ) ≤ -cMid κ * Q + hHalf κ * √(m * bConst d * Q)) :
    False := by
  have hlam := lam_sub_one_pos d
  have hm_pos : 0 < m := lt_of_lt_of_le (mul_pos hlam hQ) henergy
  set z := Q / m
  have hz0 : 0 ≤ z := div_nonneg hQ.le hm_pos.le
  have hz1 : z ≤ 1 / (lam d - 1) := by
    rw [div_le_div_iff₀ hm_pos hlam]
    linarith
  have hobj := hrange z hz0 hz1
  have hsqrt : √(m * bConst d * Q) = m * √(bConst d * z) := by
    have hbpos : 0 ≤ bConst d := (bConst_pos (by omega)).le
    have h1 : m * bConst d * Q = m ^ 2 * (bConst d * z) := by
      unfold z; field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
  have hrhs : -cMid κ * Q + hHalf κ * √(m * bConst d * Q) = m * rangeObj d κ z := by
    rw [hsqrt]
    unfold rangeObj z
    field_simp
    ring
  have hnonneg : 0 ≤ 2 * (1 - m) / (d : ℝ) := by
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  have hlt : m * rangeObj d κ z < m := by nlinarith
  linarith

/-- Global implication of Theorem `small`: once the fibrewise weighted bound
`∫ J √det(I - T^2) ≤ 1` holds on every fibre, integrating over the base and
applying `Focal.CrossingData.coefficient_equality` forces `∫ ∏ c_i = 1`,
`D_i = 1` a.e., and all focal times equal a.e. -/
theorem fibrewise_weighted_rigidity {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {d : ℕ} (A : Focal.CrossingData μ d 1)
    (W : V → ℝ) (hW_int : Integrable W μ)
    (hgap : ∀ᵐ v ∂μ, Focal.coeff (A.D v) ≤ W v)
    (hbound : (∫ v, W v ∂μ) ≤ 1) :
    (∫ v, Focal.coeff (A.D v) ∂μ) = 1 ∧
    (∀ᵐ v ∂μ, ∀ i, A.D v i = 1) := by
  have hupper : (∫ v, Focal.coeff (A.D v) ∂μ) ≤ 1 :=
    (integral_mono_ae A.coeff_int hW_int hgap).trans hbound
  have heq : (∫ v, Focal.coeff (A.D v) ∂μ) = 1 := le_antisymm hupper A.coefficient_mean
  exact ⟨heq, (A.coefficient_equality).mp heq⟩

/-- Concrete non-vacuous witness: `d = 3`, `κ = 67/10` is strictly in range. -/
theorem witness_dim_four_67_10 : InRange 3 (67 / 10) :=
  inRange_dim_four (by norm_num) le_rfl

/-- Concrete non-vacuous witness: `d = 4`, `κ = 3 ≤ 1 + 2√2` is strictly in range. -/
theorem witness_dim_five_3 : InRange 4 3 := by
  apply inRange_all_dim (by omega) (by norm_num)
  have h : (1 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

end SmallRange
end MarkedFibres
