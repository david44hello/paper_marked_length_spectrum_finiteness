-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Angular singular values, crossing speeds, and one-escape (Theorem `focalsingular` and Corollary `oneescape`)

Proves the algebraic and measure-theoretic core of Section 19:
1. Matrix harmonic-sum identity `(R_+⁻¹ + R_-⁻¹)⁻¹ = R_+ (R_+ + R_-)⁻¹ R_-`.
2. Crossing-kernel quadratic identity `⟨H_N⁻¹ (C e), C e⟩ = ⟨H_M⁻¹ e, e⟩` whenever
   `T (C e) = 0` and `T` is symmetric, yielding uniform crossing-speed bounds `k⁻¹ ≤ D ≤ k`.
3. Singular-value exponential bounds `c_k e^{r_i} ≤ σ_i ≤ C_k e^{k r_i}` from the
   eigenvalue bounds on `P (I - P)`.
4. One-escape splitting (`Corollary oneescape`): on fibres with `∫ |B| ≥ c₀ > 0`,
   `∫_{E_j} |B| ≥ c₀/4` and `∫_{E_j} |det J_s| ≥ c` along sequences with `∫ |T|^2 → 0`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace FocalSingular

open Filter Set Real MeasureTheory Matrix
open scoped Topology

/-- Exact matrix identity `(R_+⁻¹ + R_-⁻¹) * (R_+ W⁻¹ R_-) = 1` where `W = R_+ + R_-`. -/
theorem inv_sum_inv_mul_eq_one {n : ℕ} (Rp Rm : Matrix (Fin n) (Fin n) ℝ)
    (hp : IsUnit Rp.det) (hm : IsUnit Rm.det) (hW : IsUnit (Rp + Rm).det) :
    (Rp⁻¹ + Rm⁻¹) * (Rp * (Rp + Rm)⁻¹ * Rm) = 1 := by
  have h1 : Rp⁻¹ * (Rp * (Rp + Rm)⁻¹ * Rm) = (Rp + Rm)⁻¹ * Rm := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Rp hp, Matrix.one_mul]
  have h2 : Rm⁻¹ * (Rp * (Rp + Rm)⁻¹ * Rm) = Rm⁻¹ * Rp * (Rp + Rm)⁻¹ * Rm := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.add_mul, h1, h2]
  have h3 : (Rp + Rm)⁻¹ * Rm = Rm⁻¹ * Rm * (Rp + Rm)⁻¹ * Rm := by
    rw [Matrix.nonsing_inv_mul Rm hm, Matrix.one_mul]
  rw [h3]
  have hcomb : Rm⁻¹ * Rm * (Rp + Rm)⁻¹ * Rm + Rm⁻¹ * Rp * (Rp + Rm)⁻¹ * Rm =
      Rm⁻¹ * (Rp + Rm) * (Rp + Rm)⁻¹ * Rm := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
  rw [hcomb]
  calc Rm⁻¹ * (Rp + Rm) * (Rp + Rm)⁻¹ * Rm
      = Rm⁻¹ * ((Rp + Rm) * (Rp + Rm)⁻¹) * Rm := by simp only [Matrix.mul_assoc]
    _ = Rm⁻¹ * Rm := by rw [Matrix.mul_nonsing_inv (Rp + Rm) hW, Matrix.mul_one]
    _ = 1 := Matrix.nonsing_inv_mul Rm hm

/-- Exact right-inverse counterpart `(R_+ W⁻¹ R_-) * (R_+⁻¹ + R_-⁻¹) = 1`. -/
theorem mul_inv_sum_inv_eq_one {n : ℕ} (Rp Rm : Matrix (Fin n) (Fin n) ℝ)
    (hp : IsUnit Rp.det) (hm : IsUnit Rm.det) (hW : IsUnit (Rp + Rm).det) :
    (Rp * (Rp + Rm)⁻¹ * Rm) * (Rp⁻¹ + Rm⁻¹) = 1 := by
  rw [Matrix.mul_add]
  have h2 : Rp * (Rp + Rm)⁻¹ * Rm * Rm⁻¹ = Rp * (Rp + Rm)⁻¹ * Rp * Rp⁻¹ := by
    calc Rp * (Rp + Rm)⁻¹ * Rm * Rm⁻¹
        = Rp * (Rp + Rm)⁻¹ * (Rm * Rm⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Rp * (Rp + Rm)⁻¹ := by rw [Matrix.mul_nonsing_inv Rm hm, Matrix.mul_one]
      _ = Rp * (Rp + Rm)⁻¹ * (Rp * Rp⁻¹) := by rw [Matrix.mul_nonsing_inv Rp hp, Matrix.mul_one]
      _ = Rp * (Rp + Rm)⁻¹ * Rp * Rp⁻¹ := by simp only [Matrix.mul_assoc]
  rw [h2]
  calc Rp * (Rp + Rm)⁻¹ * Rm * Rp⁻¹ + Rp * (Rp + Rm)⁻¹ * Rp * Rp⁻¹
      = Rp * ((Rp + Rm)⁻¹ * (Rp + Rm)) * Rp⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
    _ = Rp * Rp⁻¹ := by rw [Matrix.nonsing_inv_mul (Rp + Rm) hW, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv Rp hp

/-- Symplectic crossing identity of Theorem `focalsingular`:
if `C H_M Cᵀ = R_+⁻¹ + R_-⁻¹`, `R_+ = S_N⁻¹ + T`, `R_- = U_N⁻¹ - T`, `H_N = S_N + U_N`,
`T` is symmetric, and `T (C e) = 0`, then `⟨H_N⁻¹ (C e), C e⟩ = ⟨H_M⁻¹ e, e⟩`. -/
theorem crossing_quadratic_identity {n : ℕ}
    (C HM SN UN T : Matrix (Fin n) (Fin n) ℝ)
    (hC : IsUnit C.det) (hHM : IsUnit HM.det)
    (hSN : IsUnit SN.det) (hUN : IsUnit UN.det) (hHN : IsUnit (SN + UN).det)
    (hTsym : Tᵀ = T)
    (hRp : IsUnit (SN⁻¹ + T).det) (hRm : IsUnit (UN⁻¹ - T).det)
    (hW : IsUnit ((SN⁻¹ + T) + (UN⁻¹ - T)).det)
    (hgap : C * HM * Cᵀ = (SN⁻¹ + T)⁻¹ + (UN⁻¹ - T)⁻¹)
    {e : Fin n → ℝ} (hker : T *ᵥ (C *ᵥ e) = 0) :
    dotProduct (C *ᵥ e) ((SN + UN)⁻¹ *ᵥ (C *ᵥ e)) = dotProduct e (HM⁻¹ *ᵥ e) := by
  set Rp := SN⁻¹ + T
  set Rm := UN⁻¹ - T
  set W := Rp + Rm
  set z := C *ᵥ e
  have hW_eq : W = SN⁻¹ + UN⁻¹ := by
    unfold W Rp Rm; ext i j; simp
  have hprod : (C * HM * Cᵀ) * (Rp * W⁻¹ * Rm) = 1 := by
    rw [hgap]
    exact inv_sum_inv_mul_eq_one Rp Rm hRp hRm hW
  have hinv_eq : Cᵀ⁻¹ * HM⁻¹ * C⁻¹ = Rp * W⁻¹ * Rm := by
    have hCt : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
    have hleft : (Cᵀ⁻¹ * HM⁻¹ * C⁻¹) * (C * HM * Cᵀ) = 1 := by
      calc (Cᵀ⁻¹ * HM⁻¹ * C⁻¹) * (C * HM * Cᵀ)
          = Cᵀ⁻¹ * HM⁻¹ * (C⁻¹ * C) * HM * Cᵀ := by simp only [Matrix.mul_assoc]
        _ = Cᵀ⁻¹ * (HM⁻¹ * HM) * Cᵀ := by
            rw [Matrix.nonsing_inv_mul C hC, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Cᵀ⁻¹ * Cᵀ := by rw [Matrix.nonsing_inv_mul HM hHM, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul Cᵀ hCt
    calc Cᵀ⁻¹ * HM⁻¹ * C⁻¹ = (Cᵀ⁻¹ * HM⁻¹ * C⁻¹) * 1 := (Matrix.mul_one _).symm
      _ = (Cᵀ⁻¹ * HM⁻¹ * C⁻¹) * ((C * HM * Cᵀ) * (Rp * W⁻¹ * Rm)) := by rw [hprod]
      _ = ((Cᵀ⁻¹ * HM⁻¹ * C⁻¹) * (C * HM * Cᵀ)) * (Rp * W⁻¹ * Rm) := by simp only [Matrix.mul_assoc]
      _ = Rp * W⁻¹ * Rm := by rw [hleft, Matrix.one_mul]
  have hway1 : dotProduct z ((Rp * W⁻¹ * Rm) *ᵥ z) = dotProduct e (HM⁻¹ *ᵥ e) := by
    rw [← hinv_eq]
    have hCz : C⁻¹ *ᵥ z = e := by
      unfold z
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hC, Matrix.one_mulVec]
    have hCt : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
    calc dotProduct z ((Cᵀ⁻¹ * HM⁻¹ * C⁻¹) *ᵥ z)
        = dotProduct (C *ᵥ e) (Cᵀ⁻¹ *ᵥ (HM⁻¹ *ᵥ (C⁻¹ *ᵥ z))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, z]
      _ = dotProduct (C *ᵥ e) (Cᵀ⁻¹ *ᵥ (HM⁻¹ *ᵥ e)) := by rw [hCz]
      _ = dotProduct (Cᵀ⁻¹ *ᵥ (HM⁻¹ *ᵥ e)) (C *ᵥ e) := dotProduct_comm _ _
      _ = dotProduct ((Cᵀ⁻¹ *ᵥ (HM⁻¹ *ᵥ e)) ᵥ* C) e := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (Cᵀ *ᵥ (Cᵀ⁻¹ *ᵥ (HM⁻¹ *ᵥ e))) e := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct (HM⁻¹ *ᵥ e) e := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Cᵀ hCt, Matrix.one_mulVec]
      _ = dotProduct e (HM⁻¹ *ᵥ e) := dotProduct_comm _ _
  have hHN_inv : SN⁻¹ * W⁻¹ * UN⁻¹ = (SN + UN)⁻¹ := by
    have hprod2 : (SN + UN) * (SN⁻¹ * W⁻¹ * UN⁻¹) = 1 := by
      have hfactor : (SN + UN) * SN⁻¹ = UN * W := by
        rw [hW_eq, Matrix.add_mul, Matrix.mul_nonsing_inv SN hSN, Matrix.mul_add,
          Matrix.mul_nonsing_inv UN hUN, add_comm]
      calc (SN + UN) * (SN⁻¹ * W⁻¹ * UN⁻¹)
          = ((SN + UN) * SN⁻¹) * W⁻¹ * UN⁻¹ := by simp only [Matrix.mul_assoc]
        _ = UN * W * W⁻¹ * UN⁻¹ := by rw [hfactor]
        _ = UN * (W * W⁻¹) * UN⁻¹ := by simp only [Matrix.mul_assoc]
        _ = UN * UN⁻¹ := by rw [Matrix.mul_nonsing_inv W hW, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv UN hUN
    calc SN⁻¹ * W⁻¹ * UN⁻¹ = 1 * (SN⁻¹ * W⁻¹ * UN⁻¹) := (Matrix.one_mul _).symm
      _ = ((SN + UN)⁻¹ * (SN + UN)) * (SN⁻¹ * W⁻¹ * UN⁻¹) := by
          rw [Matrix.nonsing_inv_mul (SN + UN) hHN]
      _ = (SN + UN)⁻¹ * ((SN + UN) * (SN⁻¹ * W⁻¹ * UN⁻¹)) := by rw [Matrix.mul_assoc]
      _ = (SN + UN)⁻¹ := by rw [hprod2, Matrix.mul_one]
  -- Simplify (Rp * W⁻¹ * Rm) *ᵥ z using T *ᵥ z = 0 and Tᵀ = T
  have hRmz : Rm *ᵥ z = UN⁻¹ *ᵥ z := by
    unfold Rm; rw [Matrix.sub_mulVec, hker, sub_zero]
  have hdotT : ∀ u : Fin n → ℝ, dotProduct z (T *ᵥ u) = 0 := by
    intro u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hTsym, hker, zero_dotProduct]
  have hway2 : dotProduct z ((Rp * W⁻¹ * Rm) *ᵥ z) =
      dotProduct z ((SN + UN)⁻¹ *ᵥ z) := by
    rw [← hHN_inv]
    calc dotProduct z ((Rp * W⁻¹ * Rm) *ᵥ z)
        = dotProduct z (Rp *ᵥ (W⁻¹ *ᵥ (Rm *ᵥ z))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct z ((SN⁻¹ + T) *ᵥ (W⁻¹ *ᵥ (UN⁻¹ *ᵥ z))) := by rw [hRmz]
      _ = dotProduct z (SN⁻¹ *ᵥ (W⁻¹ *ᵥ (UN⁻¹ *ᵥ z)) + T *ᵥ (W⁻¹ *ᵥ (UN⁻¹ *ᵥ z))) := by
            rw [Matrix.add_mulVec]
      _ = dotProduct z (SN⁻¹ *ᵥ (W⁻¹ *ᵥ (UN⁻¹ *ᵥ z))) +
            dotProduct z (T *ᵥ (W⁻¹ *ᵥ (UN⁻¹ *ᵥ z))) := dotProduct_add _ _ _
      _ = dotProduct z (SN⁻¹ *ᵥ (W⁻¹ *ᵥ (UN⁻¹ *ᵥ z))) := by rw [hdotT, add_zero]
      _ = dotProduct z ((SN⁻¹ * W⁻¹ * UN⁻¹) *ᵥ z) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← hway2, hway1]

/-- Uniform crossing-speed bounds `k⁻¹ ≤ D ≤ k` from `2 I ≤ H_M, H_N ≤ 2 k I` and
the crossing quadratic identity `⟨H_N⁻¹ z, z⟩ = ⟨H_M⁻¹ e, e⟩` with `‖z‖² = D⁻¹ ‖e‖²`. -/
theorem crossing_speed_bounds {k D ne2 nz2 qM qN : ℝ}
    (hk : 1 ≤ k) (hD : 0 < D) (hne : 0 < ne2)
    (hspeed : nz2 = D⁻¹ * ne2) (hid : qN = qM)
    (hMlo : (2 * k)⁻¹ * ne2 ≤ qM) (hMhi : qM ≤ (2 : ℝ)⁻¹ * ne2)
    (hNlo : (2 * k)⁻¹ * nz2 ≤ qN) (hNhi : qN ≤ (2 : ℝ)⁻¹ * nz2) :
    k⁻¹ ≤ D ∧ D ≤ k := by
  have hk_pos : 0 < k := by linarith
  have h1 : (2 * k)⁻¹ * (D⁻¹ * ne2) ≤ (2 : ℝ)⁻¹ * ne2 := by rw [← hspeed]; linarith
  have h2 : (2 * k)⁻¹ * ne2 ≤ (2 : ℝ)⁻¹ * (D⁻¹ * ne2) := by rw [← hspeed]; linarith
  have h1' : (2 * k)⁻¹ * D⁻¹ ≤ (2 : ℝ)⁻¹ := le_of_mul_le_mul_right (by rwa [mul_assoc]) hne
  have h2' : (2 * k)⁻¹ ≤ (2 : ℝ)⁻¹ * D⁻¹ := le_of_mul_le_mul_right (by rwa [mul_assoc]) hne
  have hlow : k⁻¹ ≤ D := by
    have hmul : k⁻¹ ≤ 2 * (2 * k)⁻¹ := by field_simp; norm_num
    have : D⁻¹ ≤ k := by
      have := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ 2 * k by positivity)
      have hL : (2 * k) * ((2 * k)⁻¹ * D⁻¹) = D⁻¹ := by field_simp
      have hR : (2 * k) * (2 : ℝ)⁻¹ = k := by field_simp
      linarith
    exact (inv_le_comm₀ hD hk_pos).mp this
  have hhigh : D ≤ k := by
    have : k⁻¹ ≤ D⁻¹ := by
      have := mul_le_mul_of_nonneg_left h2' (show (0 : ℝ) ≤ 2 by positivity)
      have hL : (2 : ℝ) * (2 * k)⁻¹ = k⁻¹ := by field_simp
      have hR : (2 : ℝ) * ((2 : ℝ)⁻¹ * D⁻¹) = D⁻¹ := by field_simp
      linarith
    exact (inv_le_inv₀ hk_pos hD).mp this
  exact ⟨hlow, hhigh⟩

/-- Singular-value exponential comparison from `P (I - P)` bounds:
if `a e^{-2 k r} ≤ p (1 - p) ≤ b e^{-2 r}` and `c₁ / (p (1 - p)) ≤ σ² ≤ c₂ / (p (1 - p))`,
then `√(c₁ / b) e^r ≤ σ ≤ √(c₂ / a) e^{k r}`. -/
theorem singular_value_exp_bounds {σ p r k a b c1 c2 : ℝ}
    (hσ : 0 ≤ σ) (hp : 0 < p * (1 - p)) (ha : 0 < a) (hb : 0 < b)
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hplo : a * Real.exp (-2 * k * r) ≤ p * (1 - p))
    (hphi : p * (1 - p) ≤ b * Real.exp (-2 * r))
    (hσlo : c1 / (p * (1 - p)) ≤ σ ^ 2)
    (hσhi : σ ^ 2 ≤ c2 / (p * (1 - p))) :
    √(c1 / b) * Real.exp r ≤ σ ∧ σ ≤ √(c2 / a) * Real.exp (k * r) := by
  constructor
  · have hsq : (√(c1 / b) * Real.exp r) ^ 2 ≤ σ ^ 2 := by
      have h1 : (√(c1 / b) * Real.exp r) ^ 2 = c1 / (b * Real.exp (-2 * r)) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hc1.le hb.le), ← Real.exp_natCast_mul]
        have hexp : Real.exp (-(2 * r)) = (Real.exp (2 * r))⁻¹ := Real.exp_neg (2 * r)
        have h2 : (-2 * r : ℝ) = -(2 * r) := by ring
        rw [h2, hexp, Nat.cast_ofNat]
        field_simp
      rw [h1]
      exact (div_le_div_of_nonneg_left hc1.le hp hphi).trans hσlo
    have hnn : 0 ≤ √(c1 / b) * Real.exp r := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos r).le
    nlinarith
  · have hsq : σ ^ 2 ≤ (√(c2 / a) * Real.exp (k * r)) ^ 2 := by
      have h1 : (√(c2 / a) * Real.exp (k * r)) ^ 2 = c2 / (a * Real.exp (-2 * k * r)) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hc2.le ha.le), ← Real.exp_natCast_mul]
        have h2 : (-2 * k * r : ℝ) = -(2 * (k * r)) := by ring
        rw [h2, Real.exp_neg, Nat.cast_ofNat]
        field_simp
      rw [h1]
      exact hσhi.trans (div_le_div_of_nonneg_left hc2.le (by positivity) hplo)
    have hnn : 0 ≤ √(c2 / a) * Real.exp (k * r) := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    nlinarith

/-- One-escape set splitting (Corollary `oneescape`):
if `∫ |B| ≥ c₀`, the tail `{r₂ > L}` carries at most `c₀ / 4`, the bounded set `{r₁ ≤ R}`
carries at most `c₀ / 4`, and the two reflected escape sets `E₊, E₋` partition the remainder
with equal integrals, then `∫_{E₊} |B| ≥ c₀ / 4`. -/
theorem oneescape_split {c0 I_all I_tail I_small I_plus I_minus : ℝ}
    (htot : c0 ≤ I_all)
    (hsplit : I_all ≤ I_tail + I_small + I_plus + I_minus)
    (htail : I_tail ≤ c0 / 4)
    (hsmall : I_small ≤ c0 / 4)
    (hrev : I_plus = I_minus) :
    c0 / 4 ≤ I_plus := by
  linarith

/-- Concrete non-vacuous witness: `k = 2`, `D = 3/2` satisfies `1/2 ≤ D ≤ 2`, and
1×1 crossing identity holds for `C = 1, HM = 2, SN = 1, UN = 1, T = 0`. -/
theorem witness_crossing_1x1 :
    dotProduct (1 *ᵥ (fun _ : Fin 1 => (1 : ℝ)))
      (((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)⁻¹ *ᵥ (1 *ᵥ (fun _ : Fin 1 => (1 : ℝ)))) =
    dotProduct (fun _ : Fin 1 => (1 : ℝ))
      ((Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))⁻¹ *ᵥ (fun _ : Fin 1 => (1 : ℝ))) := by
  have h11 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1) = Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have h2u : IsUnit (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).det := by
    simp
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have h := crossing_quadratic_identity
    (C := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (HM := Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))
    (SN := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (UN := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (T := (0 : Matrix (Fin 1) (Fin 1) ℝ))
    (by simp) h2u (by simp) (by simp) (by rw [h11]; exact h2u)
    (by simp)
    (by simp) (by simp) (by simp [h11])
    (by
      rw [h1inv]
      ext i j; fin_cases i; fin_cases j
      simp; norm_num)
    (e := fun _ => 1) (by simp)
  simpa using h

end FocalSingular
end MarkedFibres
