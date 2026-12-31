-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Determinant
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalization and the equality argument for a single crossing time -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory
namespace Focal

variable {V : Type} [TopologicalSpace V] [MeasurableSpace V] {μ : Measure V}

/-- Properties of one focal time on the unit bundle. The flow acts by
measure-preserving homeomorphisms. The common Lipschitz bound controls
difference quotients along orbits, including at multiple roots. -/
structure Orbit (μ : Measure V) (τ D : V → ℝ) where
  move : ℝ → V ≃ₜ V
  zero : ∀ v, move 0 v = v
  add : ∀ s t v, move (s+t) v = move s (move t v)
  preserve : ∀ t, MeasurePreserving (move t) μ μ
  cont : Continuous τ
  L : ℝ
  lip : ∀ v s t, |τ (move s v) - τ (move t v)| ≤ |L| * |s-t|
  derivative : ∀ᵐ v ∂μ, HasDerivAt (fun t => τ (move t v)) (D v - 1) 0

namespace Orbit
variable [BorelSpace V] [CompactSpace V] [IsProbabilityMeasure μ] {τ D : V → ℝ}
  (O : Orbit μ τ D)

include O in
theorem mean_one (hi : Integrable D μ) : (∫ v, D v ∂μ) = 1 := by
  let F := fun t v => τ (O.move t v)
  have hc (t) : Continuous (F t) := O.cont.comp (O.move t).continuous
  have hb (v : V) : LipschitzOnWith (Real.nnabs O.L) (fun t => F t v) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    exact O.lip v s t
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := fun v => D v - 1) (bound := fun _ => O.L) (μ := μ) (x₀ := 0)
    univ_mem (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hi.sub (integrable_const 1)).aestronglyMeasurable
    (Eventually.of_forall hb) (integrable_const _) O.derivative).2
  have he : (fun t => ∫ v, F t v ∂μ) = fun _ : ℝ => ∫ v, τ v ∂μ := by
    funext t
    exact (O.preserve t).integral_comp (O.move t).measurableEmbedding τ
  rw [he] at hdiff
  have h0 := hdiff.unique (hasDerivAt_const _ _)
  rw [integral_sub hi (integrable_const _)] at h0
  simpa using sub_eq_zero.mp h0

omit [BorelSpace V] [CompactSpace V] [IsProbabilityMeasure μ] in
theorem derivative_zero (hD : ∀ᵐ v ∂μ, D v = 1) (t : ℝ) :
    ∀ᵐ v ∂μ, HasDerivAt (fun s => τ (O.move s v)) 0 t := by
  have ha : ∀ᵐ v ∂μ, HasDerivAt (fun s => τ (O.move s v)) 0 0 := by
    filter_upwards [hD, O.derivative] with v hv hd
    simpa only [hv, sub_self] using hd
  filter_upwards [(O.preserve t).quasiMeasurePreserving.ae ha] with v hv
  have ht : HasDerivAt (fun s => τ (O.move s (O.move t v))) 0 (t + -t) := by simpa using hv
  have he := ht.comp_add_const t (-t)
  simpa only [← O.add, neg_add_cancel_right] using he

/-- Test against an arbitrary continuous function. This avoids making
a different exceptional set of orbits for each time. -/
theorem correlation (hD : ∀ᵐ v ∂μ, D v = 1) (g : V → ℝ) (hg : Continuous g) (s : ℝ) :
    (∫ v, g v * τ (O.move s v) ∂μ) = ∫ v, g v * τ v ∂μ := by
  let F := fun t v => g v * τ (O.move t v)
  let B := fun v => |g v| * |O.L|
  have hc (t) : Continuous (F t) := hg.mul (O.cont.comp (O.move t).continuous)
  have hB : Continuous B := hg.abs.mul continuous_const
  have hb (v : V) : LipschitzOnWith (Real.nnabs (B v)) (fun t => F t v) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (g v * τ (O.move a v)) (g v * τ (O.move b v)) ≤ |B v| * dist a b
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg
      (show 0 ≤ B v by unfold B; positivity)]
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (O.lip v a b) (abs_nonneg _)
  have hdiff (t : ℝ) : HasDerivAt (fun u => ∫ v, F u v ∂μ) 0 t := by
    have hh : ∀ᵐ v ∂μ, HasDerivAt (fun u => F u v) 0 t := by
      filter_upwards [O.derivative_zero hD t] with v hv
      simpa only [F, mul_zero] using hv.const_mul (g v)
    have h := (hasDerivAt_integral_of_dominated_loc_of_lip
      (F := F) (F' := fun _ => (0 : ℝ)) (bound := B) (μ := μ) (x₀ := t)
      univ_mem (Eventually.of_forall fun u => (hc u).aestronglyMeasurable)
      ((hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      aestronglyMeasurable_const (Eventually.of_forall hb)
      (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hh).2
    simpa only [integral_zero] using h
  have ht := is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
    (fun t => (hdiff t).deriv) s 0
  simpa only [F, O.zero] using ht

theorem invariant [μ.IsOpenPosMeasure] (hD : ∀ᵐ v ∂μ, D v = 1) (t : ℝ) (v : V) :
    τ (O.move t v) = τ v := by
  let g := fun w => τ (O.move t w) - τ w
  have hg : Continuous g := (O.cont.comp (O.move t).continuous).sub O.cont
  have h1 : Integrable (fun w => g w * τ (O.move t w)) μ :=
    (hg.mul (O.cont.comp (O.move t).continuous)).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun w => g w * τ w) μ := (hg.mul O.cont).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hz : (∫ w, g w * g w ∂μ) = 0 := by
    have he (w) : g w * g w = g w * τ (O.move t w) - g w * τ w := by unfold g; ring
    simp_rw [he]
    rw [integral_sub h1 h2, O.correlation hD g hg t, sub_self]
  have hi := (hg.mul hg).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have he := (integral_eq_zero_iff_of_nonneg (fun w => mul_self_nonneg (g w)) hi).mp hz
  have eq := Measure.eq_of_ae_eq he (hg.mul hg) continuous_const
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (congrFun eq v))

theorem constant [μ.IsOpenPosMeasure] (hD : ∀ᵐ v ∂μ, D v = 1)
    (v : V) (hd : DenseRange fun t => O.move t v) (w : V) : τ w = τ v := by
  exact congrFun (hd.equalizer O.cont continuous_const
    (funext (fun t => O.invariant hD t v))) w

end Orbit
end Focal

end MarkedFibres
