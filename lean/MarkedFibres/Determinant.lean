-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.FocalCosts
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Determinant inequalities before and after Jensen -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory
namespace Focal

variable {d : ℕ} {V : Type} [MeasurableSpace V] {μ : Measure V}

/-- The minimum is attained at some time where the pointwise estimate
is applicable. In the manuscript this follows from continuity and
the determinant estimate at every time on a common set of full measure. -/
structure CrossingData (μ : Measure V) (d : ℕ) (α : ℝ) where
  D : V → Fin d → ℝ
  τ : V → Fin d → ℝ
  m : V → ℝ
  positive : ∀ᵐ v ∂μ, ∀ i, 0 < D v i
  minimum : ∀ᵐ v ∂μ, ∃ t : ℝ, bound (D v) (τ v) α t ≤ m v
  normalized : ∀ i, (∫ v, D v i ∂μ) = 1
  speeds : ∀ i, Integrable (fun v => D v i) μ
  errors : ∀ i, Integrable (fun v => entropy (D v i)) μ
  pair_cost : Integrable (fun v => paired α (τ v)) μ
  minimum_int : Integrable m μ
  log_int : Integrable (fun v => log (m v)) μ
  coeff_int : Integrable (fun v => coeff (D v)) μ
  log_coeff : Integrable (fun v => log (coeff (D v))) μ

variable [IsProbabilityMeasure μ]

theorem exp_mean_log {f : V → ℝ} (hi : Integrable f μ)
    (hl : Integrable (fun v => log (f v)) μ) (hp : ∀ᵐ v ∂μ, 0 < f v) :
    exp (∫ v, log (f v) ∂μ) ≤ ∫ v, f v ∂μ := by
  have he : (Real.exp ∘ fun v => log (f v)) =ᵐ[μ] f :=
    hp.mono (fun _ hv => exp_log hv)
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ => Set.mem_univ _)) hl (hi.congr he.symm)
  exact hj.trans_eq (integral_congr_ae he)

namespace CrossingData
variable {α : ℝ} (A : CrossingData μ d α)

omit [IsProbabilityMeasure μ] in
theorem coeff_min : ∀ᵐ v ∂μ, coeff (A.D v) ≤ A.m v := by
  filter_upwards [A.minimum] with v hv
  obtain ⟨t, ht⟩ := hv
  exact (coeff_le α t _ _).trans ht

omit [IsProbabilityMeasure μ] in
theorem pos : ∀ᵐ v ∂μ, 0 < A.m v := by
  filter_upwards [A.coeff_min, A.positive] with v hv hp
  exact (coeff_pos hp).trans_le hv

omit [IsProbabilityMeasure μ] in
theorem losses : Integrable (fun v => ∑ i, entropy (A.D v i)) μ :=
  integrable_finsetSum _ (fun i _ => A.errors i)

theorem log_coeff_identity :
    2 * (∫ v, log (coeff (A.D v)) ∂μ) = ∫ v, ∑ i, entropy (A.D v i) ∂μ := by
  have h0 (i : Fin d) : Integrable (fun v => 1 - A.D v i) μ :=
    (integrable_const _).sub (A.speeds i)
  have hb : Integrable (fun v => ∑ i, (1 - A.D v i)) μ :=
    integrable_finsetSum _ (fun i _ => h0 i)
  have he : (fun v => 2 * log (coeff (A.D v))) =ᵐ[μ]
      fun v => (∑ i, entropy (A.D v i)) + ∑ i, (1-A.D v i) :=
    A.positive.mono (fun _ hv => coeff_log hv)
  have ht (i : Fin d) : (∫ v, 1 - A.D v i ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) (A.speeds i), A.normalized]
    simp
  have h := integral_congr_ae he
  rw [integral_const_mul, integral_add A.losses hb,
    integral_finsetSum _ (fun i _ => h0 i)] at h
  simpa only [ht, Finset.sum_const_zero, add_zero] using h

theorem coefficient_mean : 1 ≤ ∫ v, coeff (A.D v) ∂μ := by
  have hp := exp_mean_log A.coeff_int A.log_coeff (A.positive.mono fun _ h => coeff_pos h)
  have h : 0 ≤ ∫ v, ∑ i, entropy (A.D v i) ∂μ :=
    integral_nonneg_of_ae (A.positive.mono fun _ hv => Spectral.loss_nonneg hv)
  exact (one_le_exp_iff.mpr (by linarith [A.log_coeff_identity])).trans hp

theorem integral_bounds :
    1 ≤ (∫ v, coeff (A.D v) ∂μ) ∧ (∫ v, coeff (A.D v) ∂μ) ≤ ∫ v, A.m v ∂μ :=
  ⟨A.coefficient_mean, integral_mono_ae A.coeff_int A.minimum_int A.coeff_min⟩

theorem coefficient_equality :
    (∫ v, coeff (A.D v) ∂μ) = 1 ↔ ∀ᵐ v ∂μ, ∀ i, A.D v i = 1 := by
  constructor
  · intro he
    have hp := exp_mean_log A.coeff_int A.log_coeff (A.positive.mono fun _ h => coeff_pos h)
    rw [he, exp_le_one_iff] at hp
    have h : 0 ≤ᵐ[μ] fun v => ∑ i, entropy (A.D v i) :=
      A.positive.mono fun _ hv => Spectral.loss_nonneg hv
    have hz := (integral_eq_zero_iff_of_nonneg_ae h A.losses).mp
      (le_antisymm (by linarith [A.log_coeff_identity]) (integral_nonneg_of_ae h))
    filter_upwards [A.positive, hz] with v hv heq
    exact (Spectral.loss_zero hv).mp heq
  intro h
  have he : (fun v => coeff (A.D v)) =ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [h] with v hv
    simp [coeff, hv]
  rw [integral_congr_ae he]
  simp

/-- Pre-Jensen inequality needed for the gap in the mean logarithm. -/
theorem before_jensen :
    (∫ v, paired α (A.τ v) ∂μ) + (∫ v, ∑ i, entropy (A.D v i) ∂μ) / 2 ≤
      ∫ v, log (A.m v) ∂μ := by
  have hi : Integrable (fun v => log (coeff (A.D v)) + paired α (A.τ v)) μ :=
    A.log_coeff.add A.pair_cost
  have hh : (fun v => log (coeff (A.D v)) + paired α (A.τ v)) ≤ᵐ[μ]
      (fun v => log (A.m v)) := by
    filter_upwards [A.positive, A.minimum] with v hp hm
    obtain ⟨_, ht⟩ := hm
    exact log_bound hp ht
  have he := integral_mono_ae hi A.log_int hh
  rw [integral_add A.log_coeff A.pair_cost] at he
  linarith only [he, A.log_coeff_identity]

theorem quantitative :
    (∫ v, paired α (A.τ v) ∂μ) + (∑ i, ∫ v, entropy (A.D v i) ∂μ) / 2 ≤
      log (∫ v, A.m v ∂μ) := by
  have hj := log_le_log (exp_pos _) (exp_mean_log A.minimum_int A.log_int A.pos)
  rw [log_exp] at hj
  rw [← integral_finsetSum _ (fun i _ => A.errors i)]
  exact A.before_jensen.trans hj

end CrossingData
end Focal

end MarkedFibres
