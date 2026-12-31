-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the tested divergence equation to the mean-speed gap

The threshold argument below obtains the required power directly by
splitting at a multiple of the mean radius. In particular it permits
vanishing pointwise speed.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory
namespace Stretch

variable {p c a t γ K : ℝ}

theorem power_step (ha : 0 ≤ a) (hp : 1 ≤ p) : a^(p-1) * a = a^p := by
  rw [← Real.rpow_add_one' ha (by linarith : p-1+1 ≠ 0), sub_add_cancel]

theorem threshold (ha : 0 ≤ a) (ht : 0 ≤ t) (hp : 1 ≤ p) :
    t^(p-1) * a ≤ t^p + a^p := by
  rcases le_total a t with h | h
  · have h1 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht (p-1))
    rw [power_step ht hp] at h1
    exact h1.trans (le_add_of_nonneg_right (Real.rpow_nonneg ha _))
  · have h1 := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht h (sub_nonneg.mpr hp)) ha
    rw [power_step ha hp] at h1
    exact h1.trans (le_add_of_nonneg_left (Real.rpow_nonneg ht _))

variable {M : Type} [MeasurableSpace M] {μ : Measure M}

/-- a is the truncated radius, E the angular average speed, e the
alignment error and w the first moment paired with the gradient of a.
The divergence tests at 1 and a are recorded separately. -/
structure Tests (μ : Measure M) (p c γ K : ℝ) where
  a : M → ℝ
  E : M → ℝ
  e : M → ℝ
  w : M → ℝ
  ha : Integrable a μ
  hE : Integrable E μ
  he : Integrable e μ
  hw : Integrable w μ
  haE : Integrable (fun x => a x * E x) μ
  hae : Integrable (fun x => a x * e x) μ
  radius : ∀ᵐ x ∂μ, a x ∈ Icc (0 : ℝ) 1
  speed : ∀ᵐ x ∂μ, 0 ≤ E x
  angular : ∀ᵐ x ∂μ, c * (a x)^p * E x ≤ e x
  gradient : ∀ᵐ x ∂μ, -w x ≤ γ * a x + K * (a x * E x)
  constant_test : (∫ x, E x ∂μ) = 1 + ∫ x, e x ∂μ
  radius_test : (∫ x, a x ∂μ) = (∫ x, a x * E x ∂μ) -
    (∫ x, a x * e x ∂μ) - (∫ x, w x ∂μ)

def splitScale (γ K : ℝ) : ℝ := (1-γ)/(4*(1+K))

def coefficient (p c γ K : ℝ) : ℝ := min 1 (2*c*(splitScale γ K)^p)

theorem scale_pos (hg : γ < 1) (hk : 0 ≤ K) : 0 < splitScale γ K :=
  div_pos (sub_pos.mpr hg) (by positivity)

theorem coefficient_pos (p : ℝ) (hc : 0 < c) (hg : γ < 1) (hk : 0 ≤ K) :
    0 < coefficient p c γ K :=
  lt_min zero_lt_one (mul_pos (by positivity) (Real.rpow_pos_of_pos (scale_pos hg hk) _))

namespace Tests

variable (A : Tests μ p c γ K)

theorem error_nonneg (hc : 0 ≤ c) : 0 ≤ᵐ[μ] A.e := by
  filter_upwards [A.radius, A.speed, A.angular] with x hx hE he
  exact (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hx.1 _)) hE).trans he

theorem mean_speed (hc : 0 ≤ c) : 1 ≤ ∫ x, A.E x ∂μ := by
  rw [A.constant_test]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae (A.error_nonneg hc))

theorem absorb (hc : 0 ≤ c) (hk : 0 ≤ K) :
    4 * (splitScale γ K * ∫ x, A.a x ∂μ) ≤ ∫ x, A.a x * A.E x ∂μ := by
  have hae : 0 ≤ ∫ x, A.a x * A.e x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [A.radius, A.error_nonneg hc] with x ha he
    exact mul_nonneg ha.1 he
  have h := integral_mono_ae A.hw.neg ((A.ha.const_mul γ).add (A.haE.const_mul K)) A.gradient
  simp only [Pi.neg_apply] at h
  rw [integral_neg, integral_add' (A.ha.const_mul γ) (A.haE.const_mul K),
      integral_const_mul, integral_const_mul] at h
  unfold splitScale
  rw [← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4*(1+K))).mpr
  linarith only [h, hae, A.radius_test]

theorem weighted (hp : 1 ≤ p) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (c*t^(p-1)) * (∫ x, A.a x*A.E x ∂μ) ≤
      (c*t^p) * (∫ x, A.E x ∂μ) + (∫ x, A.e x ∂μ) := by
  have h : (fun x => (c*t^(p-1)) * (A.a x*A.E x)) ≤ᵐ[μ]
      (fun x => c*t^p * A.E x + A.e x) := by
    filter_upwards [A.radius, A.speed, A.angular] with x hx hE he
    linarith only [he, mul_le_mul_of_nonneg_right (threshold hx.1 ht hp) (mul_nonneg hc hE)]
  have htE := A.hE.const_mul (c*t^p)
  have hi : Integrable (fun x => c*t^p * A.E x + A.e x) μ := htE.add A.he
  have hb := integral_mono_ae (A.haE.const_mul _) hi h
  rwa [integral_const_mul, integral_add htE A.he, integral_const_mul] at hb

theorem small_speed (hp : 1 ≤ p) (hc : 0 ≤ c) (hg : γ < 1) (hk : 0 ≤ K)
    (hb : (∫ x, A.E x ∂μ) ≤ 2) :
    2*c*(splitScale γ K)^p * (∫ x, A.a x ∂μ)^p ≤ ∫ x, A.e x ∂μ := by
  have hn : 0 ≤ ∫ x, A.a x ∂μ := integral_nonneg_of_ae (A.radius.mono (fun _ hx => hx.1))
  let t := splitScale γ K * ∫ x, A.a x ∂μ
  have hs := (scale_pos hg hk).le
  have ht : 0 ≤ t := mul_nonneg hs hn
  have h1 : 4*t ≤ ∫ x, A.a x * A.E x ∂μ := A.absorb hc hk
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc (Real.rpow_nonneg ht (p-1)))
  have h3 := mul_le_mul_of_nonneg_left hb (mul_nonneg hc (Real.rpow_nonneg ht p))
  have h4 : 2*c*t^p ≤ ∫ x, A.e x ∂μ := by
    linarith only [h2, h3, A.weighted hp hc ht, congrArg (fun y => c*y) (power_step ht hp)]
  unfold t at h4
  rw [Real.mul_rpow hs hn, ← mul_assoc] at h4
  exact h4

theorem variable_stretch [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hc : 0 < c)
    (hg : γ < 1) (hk : 0 ≤ K) :
    1 + coefficient p c γ K * (∫ x, A.a x ∂μ)^p ≤ ∫ x, A.E x ∂μ := by
  have hn : 0 ≤ ∫ x, A.a x ∂μ := integral_nonneg_of_ae (A.radius.mono (fun _ hx => hx.1))
  rcases le_total (∫ x, A.E x ∂μ) 2 with h | h
  · rw [A.constant_test]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg hn p)).trans (A.small_speed hp hc.le hg hk h)) _
  have hu : (∫ x, A.a x ∂μ) ≤ 1 := by
    have hl := integral_mono_ae A.ha (integrable_const (1 : ℝ))
      (A.radius.mono fun _ hx => hx.2)
    simpa using hl
  have h1 := Real.rpow_le_one hn hu (by linarith : 0 ≤ p)
  have h2 := mul_le_mul_of_nonneg_right
    (show coefficient p c γ K ≤ 1 from min_le_left _ _) (Real.rpow_nonneg hn p)
  linarith

end Tests

/-- Concrete non-degenerate witness for `Stretch.Tests` on `Unit` with `Measure.dirac ()`:
`p = 2, c = 1, γ = 1/2, K = 1`, `a = 1/2 > 0`, `E = 2 > 1`, `e = 1 > 0`, `w = 0`, confirming
all six inequality and divergence-test fields hold together non-trivially. -/
def witnessTests : Tests (Measure.dirac ()) 2 1 (1 / 2) 1 where
  a := fun _ => 1 / 2
  E := fun _ => 2
  e := fun _ => 1
  w := fun _ => 0
  ha := integrable_const _
  hE := integrable_const _
  he := integrable_const _
  hw := integrable_const _
  haE := integrable_const _
  hae := integrable_const _
  radius := Eventually.of_forall fun _ => by norm_num
  speed := Eventually.of_forall fun _ => by norm_num
  angular := Eventually.of_forall fun _ => by norm_num
  gradient := Eventually.of_forall fun _ => by norm_num
  constant_test := by simp; norm_num
  radius_test := by simp; norm_num

theorem witness_variable_stretch :
    1 + coefficient 2 1 (1 / 2) 1 * (∫ x, witnessTests.a x ∂Measure.dirac ()) ^ (2 : ℝ) ≤
      ∫ x, witnessTests.E x ∂Measure.dirac () :=
  witnessTests.variable_stretch (by norm_num) zero_lt_one (by norm_num) zero_le_one

end Stretch

end MarkedFibres
