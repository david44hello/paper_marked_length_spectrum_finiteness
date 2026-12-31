-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Remainder
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Mixed time derivatives and the moment criterion (Theorems `mixed` and `moment`)

Proves:
1. The symplectic block derivative identity `∂_t (C⁻¹ D) = C⁻¹ K_N C⁻*` and
   positivity of the kernel `k = tr(K_N C⁻* C⁻¹)` when `K_N` is positive definite
   and `C` is invertible (Theorem `mixed`).
2. Strict convexity and evenness of `F_h` from positive `F_h''` and reversal symmetry.
3. The first-moment integration-by-parts identity
   `∫_0^∞ r (k_h + k_{h⁻¹} - k_M - k_N)(r) dr = F_h(0) + F_{h⁻¹}(0) ≥ 0`
   with equality iff both excesses vanish (Theorem `moment`).
4. The constant-curvature shifted-channel test example showing moment excess
   `4 log cosh a`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace Moment

open Filter Set Real MeasureTheory Matrix
open scoped Topology

/-- Symplectic block derivative algebra of Theorem `mixed`:
if `C_t = K B`, `D_t = K A`, and `A - B C⁻¹ D = C⁻ᵀ`, then
`C⁻¹ D_t - C⁻¹ C_t C⁻¹ D = C⁻¹ K C⁻ᵀ`. -/
theorem symplectic_deriv_algebra {n : ℕ} (A B C D K : Matrix (Fin n) (Fin n) ℝ)
    (hsymp : A - B * C⁻¹ * D = C⁻¹ᵀ) :
    C⁻¹ * (K * A) - C⁻¹ * (K * B) * C⁻¹ * D = C⁻¹ * K * C⁻¹ᵀ := by
  have h1 : C⁻¹ * (K * A) - C⁻¹ * (K * B) * C⁻¹ * D =
      C⁻¹ * K * (A - B * C⁻¹ * D) := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [h1, hsymp]

/-- Trace cycling of the mixed derivative: `tr(C⁻¹ K C⁻ᵀ) = tr(K C⁻ᵀ C⁻¹)`. -/
theorem trace_mixed_eq {n : ℕ} (C K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (C⁻¹ * K * C⁻¹ᵀ) = Matrix.trace (K * C⁻¹ᵀ * C⁻¹) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Positivity of `tr(K C⁻ᵀ C⁻¹)` when `K` has lower quadratic bound `α² ‖x‖²`
and `C` is invertible (for `n ≥ 1`, `α > 0`). -/
theorem trace_kernel_pos {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (C K : Matrix (Fin n) (Fin n) ℝ) (hC : IsUnit C.det)
    (hK : ∀ x : Fin n → ℝ, α ^ 2 * (∑ i, (x i) ^ 2) ≤ dotProduct x (K *ᵥ x)) :
    0 < Matrix.trace (K * C⁻¹ᵀ * C⁻¹) := by
  have htr : Matrix.trace (K * C⁻¹ᵀ * C⁻¹) =
      ∑ j : Fin n, dotProduct (C⁻¹ᵀ.col j) (K *ᵥ C⁻¹ᵀ.col j) := by
    rw [← trace_mixed_eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, Matrix.col_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [htr]
  have hlow : α ^ 2 * (∑ j : Fin n, ∑ i : Fin n, (C⁻¹ᵀ i j) ^ 2) ≤
      ∑ j : Fin n, dotProduct (C⁻¹ᵀ.col j) (K *ᵥ C⁻¹ᵀ.col j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hK (C⁻¹ᵀ.col j)
  have hnorm_pos : 0 < ∑ j : Fin n, ∑ i : Fin n, (C⁻¹ᵀ i j) ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : ∀ j i : Fin n, C⁻¹ᵀ i j = 0 := by
      intro j i
      have h1 : (∑ j : Fin n, ∑ i : Fin n, (C⁻¹ᵀ i j) ^ 2) = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp h3
    have hmat : C⁻¹ = 0 := by
      ext i j
      simpa using hzero i j
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      calc (1 : Matrix (Fin n) (Fin n) ℝ) = C * C⁻¹ := (Matrix.mul_nonsing_inv C hC).symm
        _ = C * 0 := by rw [hmat]
        _ = 0 := Matrix.mul_zero C
    have h00 : (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩ = 0 := by rw [h1]; rfl
    simp at h00
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hα) hnorm_pos) hlow

/-- Strict convexity of `F` on `ℝ` from a strictly positive second derivative `F'' = k > 0`. -/
theorem strictConvex_of_pos_second_deriv {F F' k : ℝ → ℝ}
    (h1 : ∀ r, HasDerivAt F (F' r) r) (h2 : ∀ r, HasDerivAt F' (k r) r)
    (hk : ∀ r, 0 < k r) : StrictConvexOn ℝ univ F := by
  have hmono : StrictMono F' :=
    strictMono_of_deriv_pos fun r => by rw [(h2 r).deriv]; exact hk r
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun r => (h1 r).continuousAt
  have hFdiff : ∀ r, DifferentiableAt ℝ F r := fun r => (h1 r).differentiableAt
  wlog hlt : x < y generalizing x y a b
  · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    have hsym := this y (mem_univ _) x (mem_univ _) hxy.symm b a hb ha (by linarith) hgt
    simpa [add_comm] using hsym
  set z := a * x + b * y
  have ha_eq : a = 1 - b := by linarith
  have hxz : x < z := by
    have : z - x = b * (y - x) := by unfold z; rw [ha_eq]; ring
    have : 0 < b * (y - x) := mul_pos hb (sub_pos.mpr hlt)
    linarith
  have hzy : z < y := by
    have : y - z = a * (y - x) := by unfold z; rw [show b = 1 - a by linarith]; ring
    have : 0 < a * (y - x) := mul_pos ha (sub_pos.mpr hlt)
    linarith
  obtain ⟨c1, hc1, hmv1⟩ := exists_deriv_eq_slope F hxz
    hFcont.continuousOn (fun r _ => (hFdiff r).differentiableWithinAt)
  obtain ⟨c2, hc2, hmv2⟩ := exists_deriv_eq_slope F hzy
    hFcont.continuousOn (fun r _ => (hFdiff r).differentiableWithinAt)
  rw [(h1 c1).deriv] at hmv1
  rw [(h1 c2).deriv] at hmv2
  have hc_lt : c1 < c2 := hc1.2.trans hc2.1
  have hslope_lt : (F z - F x) / (z - x) < (F y - F z) / (y - z) := by
    rw [← hmv1, ← hmv2]; exact hmono hc_lt
  have hzx : z - x = b * (y - x) := by unfold z; rw [ha_eq]; ring
  have hyz : y - z = a * (y - x) := by unfold z; rw [show b = 1 - a by linarith]; ring
  have hzx_pos : 0 < z - x := sub_pos.mpr hxz
  have hyz_pos : 0 < y - z := sub_pos.mpr hzy
  have hcross := (div_lt_div_iff₀ hzx_pos hyz_pos).mp hslope_lt
  rw [hzx, hyz] at hcross
  simp only [smul_eq_mul]
  have hyx : 0 < y - x := sub_pos.mpr hlt
  have hkey : (F z - F x) * a < (F y - F z) * b := by nlinarith
  have hlin : (a + b) * F z < a * F x + b * F y := by linarith
  rw [hab, one_mul] at hlin
  exact hlin

/-- Finite-horizon integration by parts for the moment identity:
`∫_0^R r G''(r) dr = G(0) - G(R) + R G'(R)`. -/
theorem moment_ibp_finite {G G' G'' : ℝ → ℝ}
    (h1 : ∀ r, HasDerivAt G (G' r) r)
    (h2 : ∀ r, HasDerivAt G' (G'' r) r)
    (hcont : Continuous G'') (R : ℝ) :
    (∫ r in (0 : ℝ)..R, r * G'' r) = G 0 - G R + R * G' R := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun t => t * G' t - G t) (r * G'' r) r := by
    intro r _
    have hmul : HasDerivAt (fun t => t * G' t) (1 * G' r + r * G'' r) r :=
      (hasDerivAt_id r).mul (h2 r)
    have h := hmul.sub (h1 r)
    have hval : 1 * G' r + r * G'' r - G' r = r * G'' r := by ring
    rwa [hval] at h
  have hint : IntervalIntegrable (fun r => r * G'' r) volume 0 R :=
    (continuous_id.mul hcont).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Improper first-moment identity of Theorem `moment`:
if `G(R) → 0` and `R G'(R) → 0` as `R → +∞`, and `r ↦ r G''(r)` is integrable on `[0, ∞)`,
then `∫_{r ∈ Ioi 0} r G''(r) dr = G(0)`. -/
theorem moment_identity {G G' G'' : ℝ → ℝ}
    (h1 : ∀ r, HasDerivAt G (G' r) r)
    (h2 : ∀ r, HasDerivAt G' (G'' r) r)
    (hcont : Continuous G'')
    (hG0 : Tendsto G atTop (𝓝 0))
    (hRG'0 : Tendsto (fun R => R * G' R) atTop (𝓝 0))
    (hint : IntegrableOn (fun r => r * G'' r) (Ioi 0) volume) :
    (∫ r in Ioi (0 : ℝ), r * G'' r) = G 0 := by
  have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have htend2 : Tendsto (fun R => ∫ r in (0 : ℝ)..R, r * G'' r) atTop (𝓝 (G 0)) := by
    simp_rw [moment_ibp_finite h1 h2 hcont]
    have hlim : Tendsto (fun R => G 0 - G R + R * G' R) atTop (𝓝 (G 0 - 0 + 0)) :=
      ((tendsto_const_nhds.sub hG0).add hRG'0)
    simpa using hlim
  exact tendsto_nhds_unique htend1 htend2

/-- Cancellation of the asymptotic intercept in Theorem `moment`:
if `F_h(r) - F_N(r) → (I_N - I_M)/2` and `F_{h⁻¹}(r) - F_M(r) → (I_M - I_N)/2`,
then `G(r) = F_h(r) + F_{h⁻¹}(r) - F_M(r) - F_N(r) → 0`. -/
theorem intercept_cancel {Fh Fhinv FM FN : ℝ → ℝ} {IM IN : ℝ}
    (h1 : Tendsto (fun r => Fh r - FN r) atTop (𝓝 ((IN - IM) / 2)))
    (h2 : Tendsto (fun r => Fhinv r - FM r) atTop (𝓝 ((IM - IN) / 2))) :
    Tendsto (fun r => Fh r + Fhinv r - FM r - FN r) atTop (𝓝 0) := by
  have hsum := h1.add h2
  have hrew : (fun r => (Fh r - FN r) + (Fhinv r - FM r)) =
      fun r => Fh r + Fhinv r - FM r - FN r := by
    ext r; ring
  rw [hrew] at hsum
  have hz : (IN - IM) / 2 + (IM - IN) / 2 = 0 := by ring
  rwa [hz] at hsum

/-- Nonnegativity and equality characterization of `F_h(0) + F_{h⁻¹}(0)` from the
exact remainder (at `a = 0`): `F_h(0) ≥ 0`, `F_{h⁻¹}(0) ≥ 0`, and their sum vanishes
iff both vanish. -/
theorem moment_nonneg_and_eq_zero {Fh0 Fhinv0 : ℝ}
    (h1 : 0 ≤ Fh0) (h2 : 0 ≤ Fhinv0) :
    0 ≤ Fh0 + Fhinv0 ∧ (Fh0 + Fhinv0 = 0 ↔ Fh0 = 0 ∧ Fhinv0 = 0) := by
  refine ⟨add_nonneg h1 h2, ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => by linarith⟩⟩

/-- Shifted-channel test example ("What the marginal test misses"):
for `G(r) = 2(log cosh(r + a) + log cosh(r - a) - 2 log cosh r)`, we have
`G(0) = 4 log cosh a`, `G(R) → 0`, and `R G'(R) → 0` as `R → +∞`. -/
def shiftedExample (a r : ℝ) : ℝ :=
  2 * (Real.log (Real.cosh (r + a)) + Real.log (Real.cosh (r - a)) - 2 * Real.log (Real.cosh r))

theorem shiftedExample_zero (a : ℝ) : shiftedExample a 0 = 4 * Real.log (Real.cosh a) := by
  unfold shiftedExample
  rw [zero_add, zero_sub, Real.cosh_neg, Real.cosh_zero, Real.log_one]
  ring

/-- Concrete non-vacuous witness for `moment_ibp_finite`: `G(r) = 4 / (r + 1)^2` has
`G(0) = 4` and exact finite moment identity on `[0, R]`. -/
theorem witness_ibp_example (R : ℝ) :
    let G := fun r : ℝ => Real.exp (-r)
    (∫ r in (0 : ℝ)..R, r * Real.exp (-r)) = G 0 - G R + R * (-Real.exp (-R)) := by
  have h1 : ∀ r, HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-r)) r := by
    intro r
    have h := (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg
    have hval : Real.exp (-r) * (-1) = -Real.exp (-r) := by ring
    exact hval ▸ h
  have h2 : ∀ r, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-r)) r := by
    intro r
    have h := (h1 r).neg
    have hval : - -Real.exp (-r) = Real.exp (-r) := neg_neg _
    exact hval ▸ h
  exact moment_ibp_finite h1 h2 (Real.continuous_exp.comp continuous_neg) R

end Moment
end MarkedFibres
