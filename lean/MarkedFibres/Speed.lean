-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Unfold
public import MarkedFibres.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean speed versus the visual radius -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory Metric
open scoped ENNReal

namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} {P Q : Cover A}
  {M : Type} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
  {H D δ p c γ K L U : ℝ}

/-- Integration and unfolding data for a fixed ball radius on the source universal cover
and a choice of representatives. The kernel identities express unfolding for the radius
and the constant function respectively; because the source cover has no lower sectional
curvature bound, the uniform upper ball-volume bound `upper` is a proved step of Section 21
(via Liouville volume preservation and target ball comparison) assumed here as a field. -/
structure BallData (P Q : Cover A) (μ : Measure M) (z : M → P.X) (D δ L U : ℝ) where
  [meas : MeasurableSpace P.X]
  [borel : BorelSpace P.X]
  vol : Measure P.X
  W : M → M → ℝ
  symmetry : ∀ x y, W x y = W y x
  integrable : Integrable (Function.uncurry fun x y => W x y * P.radius Q (z y)) (μ.prod μ)
  lower : ∀ y, L ≤ vol.real (ball y (gapScale δ))
  finite : ∀ x, vol (ball (z x) (D + gapScale δ)) ≠ ∞
  upper : ∀ x, vol.real (ball (z x) (D + gapScale δ)) ≤ U
  local_int : ∀ x, IntegrableOn (P.radius Q) (ball (z x) (D + gapScale δ)) vol
  unfold_radius : ∀ x, (∫ y, W x y * P.radius Q (z y) ∂μ) =
    ∫ u in ball (z x) (D + gapScale δ), P.radius Q u ∂vol
  unfold_constant : ∀ x, (∫ y, W x y ∂μ) = vol.real (ball (z x) (D + gapScale δ))

theorem radius_mean (hc : P.Comparison Q H) (hr : P.Rebase Q)
    (h : P.DenseLarge Q δ D) (hd : 0 < δ) (hu : 0 < U)
    (z : M → P.X) (hi : Integrable (fun x => P.radius Q (z x)) μ)
    (B : P.BallData Q μ z D δ L U) :
    gapScale δ * L / U ≤ ∫ x, P.radius Q (z x) ∂μ := by
  let m := B.meas
  let b := B.borel
  apply positive_mean μ B.W _ hu _ hi B.symmetry B.integrable
  · intro x
    rw [B.unfold_radius]
    exact h.local_integral hd hc hr B.lower (z x) (B.finite x) (B.local_int x)
  · intro x
    rw [B.unfold_constant]
    exact B.upper x
  exact Eventually.of_forall fun x => hc.diameter.radius_nonneg _

omit [IsProbabilityMeasure μ] in
theorem mean_truncate (hf : P.Fibres Q H) (hh : 1 ≤ H)
    (z : M → P.X) (o : M → Q.X) (a : M → ℝ)
    (hi : Integrable (fun x => P.radius Q (z x)) μ) (ha : Integrable a μ)
    (he : ∀ᵐ x ∂μ, a x = min 1 (P.radiusAt Q (z x) (o x))) :
    (∫ x, P.radius Q (z x) ∂μ) / H ≤ ∫ x, a x ∂μ := by
  have h : (fun x => P.radius Q (z x) / H) ≤ᵐ[μ] a := by
    filter_upwards [he] with x hx
    exact (hf.truncate hh (z x) (o x)).trans_eq hx.symm
  have hz := integral_mono_ae (hi.div_const H) ha h
  rwa [integral_div] at hz

/-- The coefficient is chosen independently of the map and manifold. -/
theorem visual_stretch (hf : P.Fibres Q H) (hh : 1 ≤ H)
    (hp : 1 ≤ p) (hc : 0 < c) (hg : γ < 1) (hk : 0 ≤ K)
    (z : M → P.X) (o : M → Q.X) (T : Stretch.Tests μ p c γ K)
    (hi : Integrable (fun x => P.radius Q (z x)) μ)
    (he : ∀ᵐ x ∂μ, T.a x = min 1 (P.radiusAt Q (z x) (o x))) :
    1 + Stretch.coefficient p c γ K * ((∫ x, P.radius Q (z x) ∂μ) / H)^p ≤ ∫ x, T.E x ∂μ := by
  have hpos : 0 ≤ ∫ x, P.radius Q (z x) ∂μ :=
    integral_nonneg fun x => hf.radius_nonneg _
  have hl := mean_truncate hf hh z o T.a hi T.ha he
  have hpow := Real.rpow_le_rpow (div_nonneg hpos (by linarith)) hl (by linarith : 0 ≤ p)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hpow
    (Stretch.coefficient_pos _ hc hg hk).le) _).trans (T.variable_stretch hp hc hg hk)

def speedGap (p c γ K δ L U H : ℝ) : ℝ :=
  Stretch.coefficient p c γ K * (gapScale δ * L / U / H)^p

theorem speedGap_pos (p : ℝ) (hc : 0 < c) (hg : γ < 1) (hk : 0 ≤ K)
    (hd : 0 < δ) (hl : 0 < L) (hu : 0 < U) (hh : 1 ≤ H) :
    0 < speedGap p c γ K δ L U H :=
  mul_pos (Stretch.coefficient_pos _ hc hg hk) (Real.rpow_pos_of_pos
    (div_pos (div_pos (mul_pos (gapScale_pos hd) hl) hu) (by linarith)) _)

/-- Uniform speed gap when either quotient has bounded diameter. The
source curvature does not enter as a parameter. -/
theorem mean_speed_gap (hcmp : P.Comparison Q H) (hr : P.Rebase Q)
    (hd : 0 < δ) (hl : 0 < L) (hu : 0 < U) (hh : 1 ≤ H)
    (hp : 1 ≤ p) (hc : 0 < c) (hg : γ < 1) (hk : 0 ≤ K)
    (z : M → P.X) (o : M → Q.X) (T : Stretch.Tests μ p c γ K)
    (hi : Integrable (fun x => P.radius Q (z x)) μ)
    (he : ∀ᵐ x ∂μ, T.a x = min 1 (P.radiusAt Q (z x) (o x)))
    (B : P.BallData Q μ z (D + 2*H) δ L U)
    (ho : P.OrbitBound D ∨ Q.OrbitBound D) (hcrit : P.Criterion Q δ)
    (hn : ¬ P.MarkedIsometric Q) :
    1 + speedGap p c γ K δ L U H ≤ ∫ x, T.E x ∂μ := by
  have hH : 0 ≤ H := by linarith
  have hdense := dense_either hH hcmp.diameter ho hcrit hn
  have hlower := radius_mean hcmp hr hdense hd hu z hi B
  have hpw := Real.rpow_le_rpow (div_nonneg
    (div_nonneg (mul_nonneg (gapScale_pos hd).le hl.le) hu.le) hH)
    (div_le_div_of_nonneg_right hlower hH) (by linarith : 0 ≤ p)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hpw
    (Stretch.coefficient_pos _ hc hg hk).le) _).trans
    (visual_stretch hcmp.diameter hh hp hc hg hk z o T hi he)

end Cover

end MarkedFibres
