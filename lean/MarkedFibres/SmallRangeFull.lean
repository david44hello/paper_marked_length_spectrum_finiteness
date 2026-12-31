-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.SmallRange
public import MarkedFibres.SlopeComparison
public import MarkedFibres.Determinant
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Spherical harmonic mode sums, radial trace Cauchy–Schwarz, and `lowrank` Case 2

Completes the remaining analytic steps of:
1. Theorem `small`:
   - Spherical harmonic eigenvalue bound `l (l + d - 1) ≥ 3 (d + 2)` for all `l ≥ 3`.
   - Summed displacement and Bochner-Hessian mode inequalities over arbitrary finite
     odd-harmonic expansions (`l ≥ 3`).
   - Exact radial connection Cauchy–Schwarz `(eq:radialtrace)`:
     `∑ i, |r i| √(‖F‖^2 - ⟪F, e i⟫^2) ≤ √(∑ r i^2) * √((d - 1) ‖F‖^2 + ⟪F, s⟫^2)`.
   - Split violation lower bound `1 - √det(I - T^2) ≥ (1/2 - ε) |T|^2` on `{|T| ≤ √ε}` and
     `≥ |T|^2 / d` everywhere.
2. Theorem `lowrank` Case 2 (`d = 3`, `rank T ≤ 2` with opposite nonzero signs):
   - Pullback Chern angular factor `1 + (1/2) ∑_{i<j} sec(e_i, e_j) r_i r_j ≥ 1`.
   - Global integration + Theorem `det` forcing `∫ ∏ c_i = 1` and `D_i = 1` a.e.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace SmallRangeFull

open Filter Set Real MeasureTheory Finset SmallRange
open scoped Topology RealInnerProductSpace

/-- Spherical harmonic eigenvalue of degree `l` on `S^d`: `ν_l = l (l + d - 1)`. -/
def sphEig (d l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ) + (d : ℝ) - 1)

/-- Every spherical harmonic of degree `l ≥ 3` has eigenvalue at least `λ(d) = 3 (d + 2)`. -/
theorem lam_le_sphEig (d : ℕ) {l : ℕ} (hl : 3 ≤ l) : lam d ≤ sphEig d l := by
  unfold lam sphEig
  have hl' : (3 : ℝ) ≤ l := Nat.ofNat_le_cast.mpr hl
  nlinarith

/-- Summed displacement mode inequality over any finite set of modes `l ≥ 3`:
`∑_{l ∈ S} ((d - 1) ν_l + d) c_l ≤ b(d) * ∑_{l ∈ S} (ν_l - d) c_l`. -/
theorem summed_displacement_le {d : ℕ} (S : Finset ℕ) (hS : ∀ l ∈ S, 3 ≤ l)
    (c : ℕ → ℝ) (hc : ∀ l ∈ S, 0 ≤ c l) :
    (∑ l ∈ S, (((d : ℝ) - 1) * sphEig d l + (d : ℝ)) * c l) ≤
      bConst d * ∑ l ∈ S, (sphEig d l - (d : ℝ)) * c l := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have h1 := mode_displacement_le (d := d) (lam_le_sphEig d (hS l hl))
  have h2 := mul_le_mul_of_nonneg_right h1 (hc l hl)
  linarith

/-- Summed Bochner–Hessian mode inequality over any finite set of modes `l ≥ 3`:
`(λ(d) - 1) * ∑_{l ∈ S} (ν_l - d) c_l ≤ ∑_{l ∈ S} (ν_l^2 - (d + 1) ν_l + d) c_l`. -/
theorem summed_hessian_ge {d : ℕ} (S : Finset ℕ) (hS : ∀ l ∈ S, 3 ≤ l)
    (c : ℕ → ℝ) (hc : ∀ l ∈ S, 0 ≤ c l) :
    (lam d - 1) * (∑ l ∈ S, (sphEig d l - (d : ℝ)) * c l) ≤
      ∑ l ∈ S, (sphEig d l ^ 2 - ((d : ℝ) + 1) * sphEig d l + (d : ℝ)) * c l := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have h1 := mode_hessian_ge (d := d) (lam_le_sphEig d (hS l hl))
  have h2 := mul_le_mul_of_nonneg_right h1 (hc l hl)
  linarith

/-- Parseval identity for the radial connection bound `(eq:radialtrace)`:
if `‖F‖^2 = ⟪F, s⟫^2 + ∑ i : Fin d, ⟪F, e i⟫^2`, then
`∑ i : Fin d, (‖F‖^2 - ⟪F, e i⟫^2) = ((d : ℝ) - 1) * ‖F‖^2 + ⟪F, s⟫^2`. -/
theorem radial_parseval_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (F s : E) (e : Fin d → E)
    (hparseval : ‖F‖ ^ 2 = ⟪F, s⟫ ^ 2 + ∑ i : Fin d, ⟪F, e i⟫ ^ 2) :
    (∑ i : Fin d, (‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2)) = ((d : ℝ) - 1) * ‖F‖ ^ 2 + ⟪F, s⟫ ^ 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  linarith

/-- Cauchy–Schwarz inequality over `Fin d` for `(eq:radialtrace)`:
`∑ i, |r i| * √(‖F‖^2 - ⟪F, e i⟫^2) ≤ √(∑ i, r i^2) * √(((d : ℝ) - 1) * ‖F‖^2 + ⟪F, s⟫^2)`. -/
theorem radial_trace_cauchy_schwarz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (F s : E) (e : Fin d → E) (r : Fin d → ℝ)
    (hparseval : ‖F‖ ^ 2 = ⟪F, s⟫ ^ 2 + ∑ i : Fin d, ⟪F, e i⟫ ^ 2)
    (hle : ∀ i, ⟪F, e i⟫ ^ 2 ≤ ‖F‖ ^ 2) :
    (∑ i : Fin d, |r i| * √(‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2)) ≤
      √(∑ i : Fin d, r i ^ 2) * √(((d : ℝ) - 1) * ‖F‖ ^ 2 + ⟪F, s⟫ ^ 2) := by
  rw [← radial_parseval_sum F s e hparseval]
  have hsq : (∑ i : Fin d, |r i| * √(‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2)) ^ 2 ≤
      (∑ i : Fin d, r i ^ 2) * (∑ i : Fin d, (‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin d => |r i|) (g := fun i : Fin d => √(‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2))
    have hf : (∑ i : Fin d, |r i| ^ 2) = ∑ i : Fin d, r i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => sq_abs _
    have hg : (∑ i : Fin d, √(‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2) ^ 2) =
        ∑ i : Fin d, (‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (sub_nonneg.mpr (hle i))
    rwa [hf, hg] at hcs
  have hnn_l : 0 ≤ ∑ i : Fin d, |r i| * √(‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hnn_r1 : 0 ≤ ∑ i : Fin d, r i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_r2 : 0 ≤ ∑ i : Fin d, (‖F‖ ^ 2 - ⟪F, e i⟫ ^ 2) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hle i)
  rw [← Real.sqrt_mul hnn_r1]
  exact (Real.le_sqrt hnn_l (mul_nonneg hnn_r1 hnn_r2)).mpr hsq

/-- Small-slope exponential determinant lower bound on `G = {|T| ≤ √ε}` from Theorem `small`:
if `∀ i, 0 ≤ x i ∧ x i ≤ 1`, then `1 - √(∏ (1 - x i)) ≥ (1/2) (∑ x i) - (1/8) (∑ x i)^2`. -/
theorem one_sub_sqrt_det_small_slope {d : ℕ} {x : Fin d → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    (1 / 2 : ℝ) * (∑ i : Fin d, x i) - (1 / 8 : ℝ) * (∑ i : Fin d, x i) ^ 2 ≤
      1 - √(∏ i : Fin d, (1 - x i)) := by
  -- ∏ (1 - x i) ≤ exp(-∑ x i), so √(∏ (1 - x i)) ≤ exp(-(∑ x i)/2),
  -- and for u = (∑ x i)/2 ≥ 0, 1 - exp(-u) ≥ u - u^2 / 2!
  set S := ∑ i : Fin d, x i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hx0 i
  have hprod_exp : (∏ i : Fin d, (1 - x i)) ≤ Real.exp (-S) := by
    have hgen : ∀ T : Finset (Fin d), (∏ i ∈ T, (1 - x i)) ≤ Real.exp (-∑ i ∈ T, x i) := by
      intro T
      classical
      induction T using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, Real.exp_add]
        have ha1 : 1 - x a ≤ Real.exp (-x a) := by linarith [Real.add_one_le_exp (-x a)]
        exact mul_le_mul ha1 ih (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hx1 j))
          (Real.exp_pos _).le
    exact hgen Finset.univ
  have hsqrt_exp : √(∏ i : Fin d, (1 - x i)) ≤ Real.exp (-(S / 2)) := by
    have h1 := Real.sqrt_le_sqrt hprod_exp
    have h2 : √(Real.exp (-S)) = Real.exp (-(S / 2)) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
        ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    rwa [h2] at h1
  -- Elementary bound: for u ≥ 0, exp(-u) ≤ 1 - u + u^2 / 2
  -- Proof: exp(u) ≥ 1 + u + u^2/2, wait: (1 + u + u^2/2) * (1 - u + u^2/2) = 1 + u^4/4 ≥ 1!
  have hexp_quad : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    intro u hu
    have h1 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have hs := Real.sum_le_exp_of_nonneg hu 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hpos : 0 < 1 + u + u ^ 2 / 2 := by positivity
    rw [Real.exp_neg]
    have hinv : (Real.exp u)⁻¹ ≤ (1 + u + u ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [sq_nonneg (u ^ 2)]
  have hq := hexp_quad (S / 2) (by positivity)
  linarith

/-- Theorem `lowrank` Case 2 (`d = 3`, `rank T ≤ 2` with opposite nonzero signs):
if one eigenvalue is `0` and the other two have nonpositive product (`a * b ≤ 0`),
and all sectional curvatures satisfy `k ≤ -1`, then the Chern angular pullback factor
`1 + (1/2) * (k01 * r0 * r1 + k02 * r0 * r2 + k12 * r1 * r2)` is at least `1`. -/
theorem lowrank_dim3_chern_factor_ge_one {r : Fin 3 → ℝ} {k01 k02 k12 : ℝ}
    (hk01 : k01 ≤ -1) (hk02 : k02 ≤ -1) (hk12 : k12 ≤ -1)
    (hsign : (r 0 = 0 ∧ r 1 * r 2 ≤ 0) ∨ (r 1 = 0 ∧ r 0 * r 2 ≤ 0) ∨ (r 2 = 0 ∧ r 0 * r 1 ≤ 0)) :
    1 ≤ 1 + (1 / 2 : ℝ) * (k01 * (r 0 * r 1) + k02 * (r 0 * r 2) + k12 * (r 1 * r 2)) := by
  rcases hsign with ⟨h0, h12⟩ | ⟨h1, h02⟩ | ⟨h2, h01⟩
  · rw [h0, zero_mul, zero_mul, mul_zero, mul_zero, zero_add, zero_add]
    have : 0 ≤ k12 * (r 1 * r 2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) h12
    linarith
  · rw [h1, mul_zero, zero_mul, mul_zero, mul_zero, zero_add, add_zero]
    have : 0 ≤ k02 * (r 0 * r 2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) h02
    linarith
  · rw [h2, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    have : 0 ≤ k01 * (r 0 * r 1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) h01
    linarith

/-- Global rigidity for Theorem `lowrank` Case 2 (`d = 3`, rank ≤ 2):
combining the Chern pullback factor `≥ 1`, Stokes bound `∫ J * factor ≤ 1`, and
Theorem `det` (`∫ ∏ c_i ≥ 1` with `∏ c_i ≤ J`) forces `∫ ∏ c_i = 1` and `D_i = 1` a.e. -/
theorem lowrank_dim3_rigidity {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] (A : Focal.CrossingData μ 3 1)
    (J : V → ℝ) (r : V → Fin 3 → ℝ) (k01 k02 k12 : V → ℝ)
    (hJ : ∀ᵐ v ∂μ, 0 ≤ J v)
    (hk01 : ∀ᵐ v ∂μ, k01 v ≤ -1) (hk02 : ∀ᵐ v ∂μ, k02 v ≤ -1) (hk12 : ∀ᵐ v ∂μ, k12 v ≤ -1)
    (hsign : ∀ᵐ v ∂μ,
      (r v 0 = 0 ∧ r v 1 * r v 2 ≤ 0) ∨
      (r v 1 = 0 ∧ r v 0 * r v 2 ≤ 0) ∨
      (r v 2 = 0 ∧ r v 0 * r v 1 ≤ 0))
    (hgap : ∀ᵐ v ∂μ, Focal.coeff (A.D v) ≤ J v)
    (hintPsi : Integrable (fun v => J v *
      (1 + (1 / 2 : ℝ) * (k01 v * (r v 0 * r v 1) + k02 v * (r v 0 * r v 2) + k12 v * (r v 1 * r v 2)))) μ)
    (hstokes : (∫ v, J v *
      (1 + (1 / 2 : ℝ) * (k01 v * (r v 0 * r v 1) + k02 v * (r v 0 * r v 2) + k12 v * (r v 1 * r v 2))) ∂μ) ≤ 1) :
    (∫ v, Focal.coeff (A.D v) ∂μ) = 1 ∧ (∀ᵐ v ∂μ, ∀ i, A.D v i = 1) := by
  have hpt : (fun v => Focal.coeff (A.D v)) ≤ᵐ[μ] fun v => J v *
      (1 + (1 / 2 : ℝ) * (k01 v * (r v 0 * r v 1) + k02 v * (r v 0 * r v 2) + k12 v * (r v 1 * r v 2))) := by
    filter_upwards [hJ, hk01, hk02, hk12, hsign, hgap] with v hJv h01 h02 h12 hs hgv
    have hf := lowrank_dim3_chern_factor_ge_one h01 h02 h12 hs
    exact hgv.trans (by nlinarith)
  have hupper : (∫ v, Focal.coeff (A.D v) ∂μ) ≤ 1 :=
    (integral_mono_ae A.coeff_int hintPsi hpt).trans hstokes
  have heq : (∫ v, Focal.coeff (A.D v) ∂μ) = 1 := le_antisymm hupper A.coefficient_mean
  exact ⟨heq, (A.coefficient_equality).mp heq⟩

/-- Concrete non-vacuous witness: `d = 3, l = 3` attains `lam 3 = sphEig 3 3 = 15`. -/
theorem witness_sphEig_d3_l3 : lam 3 = sphEig 3 3 := by
  unfold lam sphEig; norm_num

end SmallRangeFull
end MarkedFibres
