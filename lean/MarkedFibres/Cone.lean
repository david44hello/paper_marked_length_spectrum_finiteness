-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Determinant
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Quantitative restriction on pairs with the same sign (Theorem `cone`)

Proves the lower and upper integral estimates
`1/2 * ∫ J M^2 ≤ ∫ (J - 1) ≤ H_d(b) * ∫ J P`
and the resulting isometric descent under `P ≤ δ M^2` for `δ < 1 / (2 H_d(b))`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace Cone

open Filter Set Real MeasureTheory Finset
open scoped Topology

/-- Maximum absolute eigenvalue `M = max_i |s_i|`. -/
def maxAbs {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i => |s i|)

theorem le_maxAbs {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) (i : Fin d) :
    |s i| ≤ maxAbs hd s :=
  Finset.le_sup' (fun j => |s j|) (Finset.mem_univ i)

theorem maxAbs_nonneg {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) : 0 ≤ maxAbs hd s :=
  (abs_nonneg (s ⟨0, hd⟩)).trans (le_maxAbs hd s ⟨0, hd⟩)

theorem maxAbs_le_iff {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) {c : ℝ} :
    maxAbs hd s ≤ c ↔ ∀ i, |s i| ≤ c := by
  unfold maxAbs
  exact ⟨fun h i => (Finset.le_sup' (fun j => |s j|) (Finset.mem_univ i)).trans h,
    fun h => Finset.sup'_le _ _ fun i _ => h i⟩

/-- Sum of positive same-sign products `P = ∑_{i < j} (s_i s_j)_+`. -/
def posPairSum {d : ℕ} (s : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, if i < j then max 0 (s i * s j) else 0

theorem posPairSum_nonneg {d : ℕ} (s : Fin d → ℝ) : 0 ≤ posPairSum s := by
  unfold posPairSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_max_left 0 _
  · exact le_rfl

/-- Triple absolute sum `∑_{i < j < k} |s_i s_j s_k|`. -/
def tripleAbsSum {d : ℕ} (s : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
    if i < j ∧ j < k then |s i * s j * s k| else 0

/-- For any three reals in `[-1, 1]`, at least one pair has nonnegative product,
so `|x y z|` is bounded by the sum of the three positive pairwise products. -/
theorem triple_pointwise {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x * y * z| ≤ max 0 (x * y) + max 0 (x * z) + max 0 (y * z) := by
  have h1 : 0 ≤ max 0 (x * y) := le_max_left _ _
  have h2 : 0 ≤ max 0 (x * z) := le_max_left _ _
  have h3 : 0 ≤ max 0 (y * z) := le_max_left _ _
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0 <;>
    rcases le_total 0 z with hz0 | hz0
  · have hxy : x * y ≤ max 0 (x * y) := le_max_right _ _
    have habs : |x * y * z| = (x * y) * |z| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx0 hy0)]
    have hle : (x * y) * |z| ≤ x * y := mul_le_of_le_one_right (mul_nonneg hx0 hy0) hz
    linarith
  · have hxy : x * y ≤ max 0 (x * y) := le_max_right _ _
    have habs : |x * y * z| = (x * y) * |z| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx0 hy0)]
    have hle : (x * y) * |z| ≤ x * y := mul_le_of_le_one_right (mul_nonneg hx0 hy0) hz
    linarith
  · have hxz : x * z ≤ max 0 (x * z) := le_max_right _ _
    have habs : |x * y * z| = (x * z) * |y| := by
      rw [show x * y * z = (x * z) * y by ring, abs_mul, abs_of_nonneg (mul_nonneg hx0 hz0)]
    have hle : (x * z) * |y| ≤ x * z := mul_le_of_le_one_right (mul_nonneg hx0 hz0) hy
    linarith
  · have hyz : y * z ≤ max 0 (y * z) := le_max_right _ _
    have habs : |x * y * z| = (y * z) * |x| := by
      rw [show x * y * z = (y * z) * x by ring, abs_mul,
        abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hy0 hz0)]
    have hle : (y * z) * |x| ≤ y * z :=
      mul_le_of_le_one_right (mul_nonneg_of_nonpos_of_nonpos hy0 hz0) hx
    linarith
  · have hyz : y * z ≤ max 0 (y * z) := le_max_right _ _
    have habs : |x * y * z| = (y * z) * |x| := by
      rw [show x * y * z = (y * z) * x by ring, abs_mul, abs_of_nonneg (mul_nonneg hy0 hz0)]
    have hle : (y * z) * |x| ≤ y * z := mul_le_of_le_one_right (mul_nonneg hy0 hz0) hx
    linarith
  · have hxz : x * z ≤ max 0 (x * z) := le_max_right _ _
    have habs : |x * y * z| = (x * z) * |y| := by
      rw [show x * y * z = (x * z) * y by ring, abs_mul,
        abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx0 hz0)]
    have hle : (x * z) * |y| ≤ x * z :=
      mul_le_of_le_one_right (mul_nonneg_of_nonpos_of_nonpos hx0 hz0) hy
    linarith
  · have hxy : x * y ≤ max 0 (x * y) := le_max_right _ _
    have habs : |x * y * z| = (x * y) * |z| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)]
    have hle : (x * y) * |z| ≤ x * y :=
      mul_le_of_le_one_right (mul_nonneg_of_nonpos_of_nonpos hx0 hy0) hz
    linarith
  · have hxy : x * y ≤ max 0 (x * y) := le_max_right _ _
    have habs : |x * y * z| = (x * y) * |z| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)]
    have hle : (x * y) * |z| ≤ x * y :=
      mul_le_of_le_one_right (mul_nonneg_of_nonpos_of_nonpos hx0 hy0) hz
    linarith

/-- Each ordered pair `a < b` lies in exactly `d - 2` ordered triples `i < j < k`. -/
theorem triple_count_pair {d : ℕ} (a b : Fin d) (hab : a < b) :
    (∑ k : Fin d, if b < k then (1 : ℝ) else 0) +
    (∑ j : Fin d, if a < j ∧ j < b then (1 : ℝ) else 0) +
    (∑ i : Fin d, if i < a then (1 : ℝ) else 0) = (d : ℝ) - 2 := by
  have hdisj : ∀ x : Fin d,
      (if b < x then (1 : ℝ) else 0) +
      (if a < x ∧ x < b then (1 : ℝ) else 0) +
      (if x < a then (1 : ℝ) else 0) =
      if x = a ∨ x = b then 0 else 1 := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [not_lt_of_gt hab]
    · by_cases hxb : x = b
      · subst hxb; simp [not_lt_of_gt hab]
      · simp only [hxa, hxb, or_self, ↓reduceIte]
        rcases lt_or_gt_of_ne hxa with h1 | h1
        · have h2 : ¬ b < x := not_lt_of_gt (h1.trans hab)
          have h3 : ¬ (a < x ∧ x < b) := fun h => not_lt_of_gt h1 h.1
          simp [h1, h2, h3]
        · rcases lt_or_gt_of_ne hxb with h2 | h2
          · have h3 : ¬ x < a := not_lt_of_gt h1
            have h4 : ¬ b < x := not_lt_of_gt h2
            simp [h1, h2, h3, h4]
          · have h3 : ¬ x < a := not_lt_of_gt h1
            have h4 : ¬ (a < x ∧ x < b) := fun h => not_lt_of_gt h2 h.2
            simp [h2, h3, h4]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [hdisj]
  have hsplit : (∑ x : Fin d, if x = a ∨ x = b then (0 : ℝ) else 1) +
      (∑ x : Fin d, if x = a ∨ x = b then (1 : ℝ) else 0) = ∑ _x : Fin d, (1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have htwo : (∑ x : Fin d, if x = a ∨ x = b then (1 : ℝ) else 0) = 2 := by
    have hne : a ≠ b := ne_of_lt hab
    have hrew : ∀ x : Fin d, (if x = a ∨ x = b then (1 : ℝ) else 0) =
        (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      intro x
      by_cases h1 : x = a
      · subst h1; simp [hne]
      · by_cases h2 : x = b
        · subst h2; simp [hne.symm]
        · simp [h1, h2]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hcard : (∑ _x : Fin d, (1 : ℝ)) = (d : ℝ) := by simp
  linarith

/-- Key combinatorial inequality of Theorem `cone`: for `|s_i| ≤ 1`,
`∑_{i < j < k} |s_i s_j s_k| ≤ (d - 2) ∑_{i < j} (s_i s_j)_+`. -/
theorem triple_le_pair {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    tripleAbsSum s ≤ ((d : ℝ) - 2) * posPairSum s := by
  unfold tripleAbsSum posPairSum
  have hstep : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (if i < j ∧ j < k then |s i * s j * s k| else 0) ≤
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (if i < j ∧ j < k then
        max 0 (s i * s j) + max 0 (s i * s k) + max 0 (s j * s k) else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    split_ifs
    · exact triple_pointwise (hs i) (hs j) (hs k)
    · exact le_rfl
  refine hstep.trans_eq ?_
  have hsplit : ∀ i j k : Fin d,
      (if i < j ∧ j < k then
        max 0 (s i * s j) + max 0 (s i * s k) + max 0 (s j * s k) else 0) =
      (if i < j ∧ j < k then max 0 (s i * s j) else 0) +
      (if i < j ∧ j < k then max 0 (s i * s k) else 0) +
      (if i < j ∧ j < k then max 0 (s j * s k) else 0) := by
    intro i j k; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hS1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if i < j ∧ j < k then max 0 (s i * s j) else 0) =
      ∑ a : Fin d, ∑ b : Fin d,
        if a < b then max 0 (s a * s b) * (∑ k : Fin d, if b < k then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, true_and, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    · simp [hab]
  have hS2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if i < j ∧ j < k then max 0 (s i * s k) else 0) =
      ∑ a : Fin d, ∑ b : Fin d,
        if a < b then max 0 (s a * s b) * (∑ j : Fin d, if a < j ∧ j < b then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · exact (hab (h.1.trans h.2)).elim
      · rfl
  have hS3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      if i < j ∧ j < k then max 0 (s j * s k) else 0) =
      ∑ a : Fin d, ∑ b : Fin d,
        if a < b then max 0 (s a * s b) * (∑ i : Fin d, if i < a then (1 : ℝ) else 0) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, and_true, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · simp [hab]
  rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, ite_true]
    have hc := triple_count_pair a b hab
    linear_combination max 0 (s a * s b) * hc
  · simp [hab]

/-- Elementary inequality `m^2 / 2 ≤ 1 - √(1 - m^2)` for `0 ≤ m ≤ 1`. -/
theorem half_sq_le_one_sub_sqrt {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    m ^ 2 / 2 ≤ 1 - √(1 - m ^ 2) := by
  have h1 : 0 ≤ 1 - m ^ 2 / 2 := by nlinarith
  have h2 : √(1 - m ^ 2) ≤ 1 - m ^ 2 / 2 := by
    rw [Real.sqrt_le_left h1]
    nlinarith [sq_nonneg (m ^ 2)]
  linarith

/-- Radial exponential integral bound `∫_0^ℓ exp(-3 α s) ds ≤ 1 / (3 α)` for `α > 0, ℓ ≥ 0`. -/
theorem exp_three_integral_le {α ℓ : ℝ} (hα : 0 < α) (_hℓ : 0 ≤ ℓ) :
    (∫ s in (0 : ℝ)..ℓ, exp (-3 * α * s)) ≤ 1 / (3 * α) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) ℓ,
      HasDerivAt (fun t => -(exp (-3 * α * t)) / (3 * α)) (exp (-3 * α * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun t => -3 * α * t) (-3 * α) s := by
      simpa using (hasDerivAt_id s).const_mul (-3 * α)
    have h2 : HasDerivAt (fun t => exp (-3 * α * t)) (exp (-3 * α * s) * (-3 * α)) s :=
      (Real.hasDerivAt_exp (-3 * α * s)).comp s h1
    have h3 : HasDerivAt (fun t => -(exp (-3 * α * t)) / (3 * α))
        (-(exp (-3 * α * s) * (-3 * α)) / (3 * α)) s :=
      (h2.neg).div_const (3 * α)
    have hne : (3 * α : ℝ) ≠ 0 := by positivity
    have heq : -(exp (-3 * α * s) * (-3 * α)) / (3 * α) = exp (-3 * α * s) := by
      field_simp
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun s => exp (-3 * α * s)) volume 0 ℓ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 ℓ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, exp_zero]
  have hexp : 0 ≤ exp (-3 * α * ℓ) := (exp_pos _).le
  have hpos : 0 < 3 * α := by positivity
  rw [show -exp (-3 * α * ℓ) / (3 * α) - -1 / (3 * α) = (1 - exp (-3 * α * ℓ)) / (3 * α) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- The constant `H_d(b) = b / (d - 1) + d (d - 2)^2 b^2 (1 + b)^(d - 3)` from Theorem `cone`. -/
def Hconst (d : ℕ) (b : ℝ) : ℝ :=
  b / ((d : ℝ) - 1) + (d : ℝ) * ((d : ℝ) - 2) ^ 2 * b ^ 2 * (1 + b) ^ (d - 3)

theorem Hconst_pos {d : ℕ} (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) : 0 < Hconst d b := by
  unfold Hconst
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    linarith
  positivity

/-- Packaged fibrewise and global data for Theorem `cone`. -/
structure ConeData {V : Type} [MeasurableSpace V] (μ : Measure V) (d : ℕ) (hd : 3 ≤ d) (b : ℝ) where
  J : V → ℝ
  s : V → Fin d → ℝ
  prodC : V → ℝ
  J_nonneg : ∀ᵐ v ∂μ, 0 ≤ J v
  slope_bound : ∀ᵐ v ∂μ, ∀ i, |s v i| ≤ 1
  prodC_bound : ∀ᵐ v ∂μ, prodC v ≤ J v * √(1 - maxAbs (by omega) (s v) ^ 2)
  prodC_mean : 1 ≤ ∫ v, prodC v ∂μ
  int_J : Integrable J μ
  int_prodC : Integrable prodC μ
  int_JM2 : Integrable (fun v => J v * maxAbs (by omega) (s v) ^ 2) μ
  int_JP : Integrable (fun v => J v * posPairSum (s v)) μ
  int_Jtriple : Integrable (fun v => J v * tripleAbsSum (s v)) μ
  stokes_upper :
    (∫ v, (J v - 1) ∂μ) ≤
      (b / ((d : ℝ) - 1)) * (∫ v, J v * posPairSum (s v) ∂μ) +
      ((d : ℝ) * ((d : ℝ) - 2) * b ^ 2 * (1 + b) ^ (d - 3)) *
        (∫ v, J v * tripleAbsSum (s v) ∂μ)

namespace ConeData

variable {V : Type} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
  {d : ℕ} {hd : 3 ≤ d} {b : ℝ} (C : ConeData μ d hd b)

/-- Lower bound of Theorem `cone`: `(1/2) ∫ J M^2 ≤ ∫ (J - 1)`. -/
theorem lower_bound :
    (1 / 2 : ℝ) * (∫ v, C.J v * maxAbs (by omega) (C.s v) ^ 2 ∂μ) ≤ ∫ v, (C.J v - 1) ∂μ := by
  have hpt : (fun v => (1 / 2 : ℝ) * (C.J v * maxAbs (by omega) (C.s v) ^ 2)) ≤ᵐ[μ]
      fun v => C.J v - C.prodC v := by
    filter_upwards [C.J_nonneg, C.slope_bound, C.prodC_bound] with v hJ hs hpc
    have hm0 : 0 ≤ maxAbs (by omega) (C.s v) := maxAbs_nonneg (by omega) (C.s v)
    have hm1 : maxAbs (by omega) (C.s v) ≤ 1 := (maxAbs_le_iff (by omega) (C.s v)).mpr hs
    have hsq := half_sq_le_one_sub_sqrt hm0 hm1
    have hmul := mul_le_mul_of_nonneg_left hsq hJ
    linarith
  have hint1 : Integrable (fun v => (1 / 2 : ℝ) * (C.J v * maxAbs (by omega) (C.s v) ^ 2)) μ :=
    C.int_JM2.const_mul _
  have hint2 : Integrable (fun v => C.J v - C.prodC v) μ := C.int_J.sub C.int_prodC
  have hle := integral_mono_ae hint1 hint2 hpt
  rw [integral_const_mul, integral_sub C.int_J C.int_prodC] at hle
  rw [integral_sub C.int_J (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  linarith [C.prodC_mean]

omit [IsProbabilityMeasure μ] in
/-- Upper bound of Theorem `cone`: `∫ (J - 1) ≤ H_d(b) ∫ J P`. -/
theorem upper_bound (hb : 0 ≤ b) :
    (∫ v, (C.J v - 1) ∂μ) ≤ Hconst d b * ∫ v, C.J v * posPairSum (C.s v) ∂μ := by
  have htriple : (fun v => C.J v * tripleAbsSum (C.s v)) ≤ᵐ[μ]
      fun v => ((d : ℝ) - 2) * (C.J v * posPairSum (C.s v)) := by
    filter_upwards [C.J_nonneg, C.slope_bound] with v hJ hs
    have ht := triple_le_pair (C.s v) hs
    have hmul := mul_le_mul_of_nonneg_left ht hJ
    linarith
  have hint := integral_mono_ae C.int_Jtriple (C.int_JP.const_mul _) htriple
  rw [integral_const_mul] at hint
  have hcoeff : 0 ≤ (d : ℝ) * ((d : ℝ) - 2) * b ^ 2 * (1 + b) ^ (d - 3) := by
    have hd2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
      linarith
    positivity
  have hstep := C.stokes_upper.trans (add_le_add_right (mul_le_mul_of_nonneg_left hint hcoeff) _)
  unfold Hconst
  linarith

/-- Consequence of Theorem `cone`: if `P ≤ δ M^2` a.e. with `δ < 1 / (2 H_d(b))`,
then `J M^2 = 0` a.e. -/
theorem pinch_ae_zero {δ : ℝ} (hb : 0 < b) (hδ : δ < 1 / (2 * Hconst d b))
    (hpinch : ∀ᵐ v ∂μ, posPairSum (C.s v) ≤ δ * maxAbs (by omega) (C.s v) ^ 2) :
    ∀ᵐ v ∂μ, C.J v * maxAbs (by omega) (C.s v) ^ 2 = 0 := by
  have hH : 0 < Hconst d b := Hconst_pos hd hb
  have hJM_nonneg : 0 ≤ᵐ[μ] fun v => C.J v * maxAbs (by omega) (C.s v) ^ 2 := by
    filter_upwards [C.J_nonneg] with v hJ
    positivity
  have hJP_le : (∫ v, C.J v * posPairSum (C.s v) ∂μ) ≤
      δ * ∫ v, C.J v * maxAbs (by omega) (C.s v) ^ 2 ∂μ := by
    have hpt : (fun v => C.J v * posPairSum (C.s v)) ≤ᵐ[μ]
        fun v => δ * (C.J v * maxAbs (by omega) (C.s v) ^ 2) := by
      filter_upwards [C.J_nonneg, hpinch] with v hJ hp
      have := mul_le_mul_of_nonneg_left hp hJ
      linarith
    simpa [integral_const_mul] using integral_mono_ae C.int_JP (C.int_JM2.const_mul δ) hpt
  have hlow := C.lower_bound
  have hup := C.upper_bound hb.le
  have hmean_nonneg : 0 ≤ ∫ v, C.J v * maxAbs (by omega) (C.s v) ^ 2 ∂μ :=
    integral_nonneg_of_ae hJM_nonneg
  have hcoeff_lt : Hconst d b * δ < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Hconst d b)).mp hδ
    linarith
  have hmean_zero : (∫ v, C.J v * maxAbs (by omega) (C.s v) ^ 2 ∂μ) = 0 := by
    by_contra hne
    have hpos : 0 < ∫ v, C.J v * maxAbs (by omega) (C.s v) ^ 2 ∂μ :=
      lt_of_le_of_ne hmean_nonneg (Ne.symm hne)
    have h1 := hlow.trans (hup.trans (mul_le_mul_of_nonneg_left hJP_le hH.le))
    nlinarith
  exact (integral_eq_zero_iff_of_nonneg_ae hJM_nonneg C.int_JM2).mp hmean_zero

/-- Continuous full-support upgrade: if `J > 0` everywhere and `M` is continuous,
then `s = 0` everywhere. -/
theorem pinch_eq_zero [TopologicalSpace V] [μ.IsOpenPosMeasure]
    {δ : ℝ} (hb : 0 < b) (hδ : δ < 1 / (2 * Hconst d b))
    (hpinch : ∀ᵐ v ∂μ, posPairSum (C.s v) ≤ δ * maxAbs (by omega) (C.s v) ^ 2)
    (hJpos : ∀ v, 0 < C.J v) (hcont : Continuous fun v => maxAbs (by omega) (C.s v)) :
    ∀ v i, C.s v i = 0 := by
  have hae := C.pinch_ae_zero hb hδ hpinch
  have hM_ae : ∀ᵐ v ∂μ, maxAbs (by omega) (C.s v) = 0 := by
    filter_upwards [hae] with v hv
    rcases mul_eq_zero.mp hv with hJ | hM
    · exact ((hJpos v).ne' hJ).elim
    · exact sq_eq_zero_iff.mp hM
  have hM_eq : ∀ v, maxAbs (by omega) (C.s v) = 0 :=
    congrFun (Measure.eq_of_ae_eq hM_ae hcont continuous_const)
  intro v i
  have hle : |C.s v i| ≤ 0 := by
    have := le_maxAbs (by omega) (C.s v) i
    simpa [hM_eq v] using this
  exact abs_nonpos_iff.mp hle

end ConeData

/-- Non-vacuous witness: isometric data in dimension `d = 3`, `b = 1`, `H_3(1) = 7/2`. -/
def isometricWitness : ConeData (Measure.dirac (0 : Fin 1)) 3 (by omega) 1 where
  J := fun _ => 1
  s := fun _ _ => 0
  prodC := fun _ => 1
  J_nonneg := Eventually.of_forall fun _ => zero_le_one
  slope_bound := Eventually.of_forall fun _ _ => by simp
  prodC_bound := Eventually.of_forall fun _ => by
    have h0 : maxAbs (d := 3) (by omega) (fun _ => 0) = 0 :=
      le_antisymm ((maxAbs_le_iff _ _).mpr fun _ => by simp) (maxAbs_nonneg _ _)
    simp [h0]
  prodC_mean := by simp
  int_J := integrable_const _
  int_prodC := integrable_const _
  int_JM2 := by
    have h0 : maxAbs (d := 3) (by omega) (fun _ => 0) = 0 :=
      le_antisymm ((maxAbs_le_iff _ _).mpr fun _ => by simp) (maxAbs_nonneg _ _)
    simp [h0]
  int_JP := by simp [posPairSum]
  int_Jtriple := by simp [tripleAbsSum]
  stokes_upper := by simp [posPairSum, tripleAbsSum]

theorem witness_Hconst : Hconst 3 1 = 7 / 2 := by
  unfold Hconst; norm_num

end Cone
end MarkedFibres
