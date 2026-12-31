-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.WeakRound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exceptional base points and the integrated comparison

Instead of integrating on the exceptional set first, use a pointwise
Young estimate there with the same arbitrarily small energy coefficient
as on the regular set. The price is a constant times ε times the L¹ error.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory

namespace Round
variable {Z : Type} [TopologicalSpace Z] {κ : ℝ} (F : Sphere Z κ)

/-- m is the spherical pairing, k the curvature cost, e the joint
energy, b the fibrewise L¹ error and u the squared L² smoothing error.
The last two bounds come from integration by parts on one sphere and
Cauchy–Schwarz, respectively. -/
structure FibreBounds (C ε m k e b u : ℝ) : Prop where
  cost : 0 ≤ k
  energy : 0 ≤ e
  defect : 0 ≤ b
  smoothing : 0 ≤ u
  normalized : ∃ r, F.Scaled m k e r ∧ r ≤ C * (b^2 + u)
  size : m^2 ≤ C^2 * ε^2 * e

variable {F} {C ε m k e b u γ : ℝ}

theorem exception (h : FibreBounds F C ε m k e b u) (hg : 0 < γ)
    (he : 0 ≤ ε) (hb : ε ≤ b) :
    m ≤ γ*e + C^2 / (4*γ) * (ε*b) := by
  by_cases hz : e = 0
  · have hsz := h.size
    rw [hz, mul_zero] at hsz
    have hm : m ≤ 0 := by
      by_contra! hpos
      exact (not_lt.mpr hsz) (sq_pos_of_pos hpos)
    exact hm.trans (add_nonneg (mul_nonneg hg.le h.energy)
      (mul_nonneg (by positivity) (mul_nonneg he h.defect)))
  have hp := lt_of_le_of_ne h.energy (Ne.symm hz)
  have hu : 4*γ*e*m ≤ 4*γ^2*e^2 + C^2*ε*b*e := by
    have hv : ε^2 ≤ ε*b := by nlinarith
    have hw := mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg C) h.energy)
    linarith only [h.size, sq_nonneg (m-2*γ*e), hw]
  have hdiv : C^2 / (4*γ) * (4*γ) = C^2 := div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*γ*e by positivity)
  linarith only [hu, congrArg (fun t => t * (ε*b*e)) hdiv]

theorem all_fibres [CompactSpace Z] (F : Sphere Z κ) (hk : 1 ≤ κ)
    (hc : 0 ≤ C) (hg : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε m k e b u, 0 ≤ ε → FibreBounds F C ε m k e b u →
      m ≤ factor κ * k + γ * e + B * (ε*b + u) := by
  obtain ⟨L, hl, estimate⟩ := F.weak_round hk hg
  let B := L*C + C^2 / (4*γ)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro ε m k e b u he h
  have hn := h.defect
  have hs := h.smoothing
  rcases le_total b ε with hb | hb
  · obtain ⟨r, hr, ht⟩ := h.normalized
    have h1 : b^2 ≤ ε*b := by nlinarith
    have h2 : r ≤ C * (ε*b+u) :=
      ht.trans (mul_le_mul_of_nonneg_left (add_le_add_left h1 u) hc)
    have h3 : L*C ≤ B := le_add_of_nonneg_right (by positivity)
    linarith only [estimate _ _ _ _ hr, mul_le_mul_of_nonneg_left h2 hl,
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ ε*b+u by positivity)]
  · have h1 : C^2 / (4*γ) ≤ B := le_add_of_nonneg_left (by positivity)
    linarith only [exception h hg he hb, mul_nonneg (factor_bounds hk).1 h.cost,
      mul_le_mul_of_nonneg_right h1 (mul_nonneg he hn), mul_nonneg hB hs]

/-- Normalized base averages. All estimates are in terms of the same
nonnegative angular deficit D and the same constant C. -/
structure Averages {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (F : Sphere Z κ) (C ε D : ℝ) where
  mixed : Y → ℝ
  cost : Y → ℝ
  energy : Y → ℝ
  defect : Y → ℝ
  smoothing : Y → ℝ
  integrable_m : Integrable mixed μ
  integrable_k : Integrable cost μ
  integrable_e : Integrable energy μ
  integrable_b : Integrable defect μ
  integrable_u : Integrable smoothing μ
  fibres : ∀ᵐ y ∂μ, FibreBounds F C ε (mixed y) (cost y) (energy y) (defect y) (smoothing y)
  goodcost : ∫ y, cost y ∂μ ≤ 2*D
  energy_bound : ∫ y, energy y ∂μ ≤ C*D
  raw_error : ∫ y, defect y ∂μ ≤ C*D
  smooth_error : ∫ y, smoothing y ∂μ ≤ C*ε^2*D

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {D B : ℝ}

/-- The two error terms are both small relative to D, even for a
sequence with D tending to zero much faster than ε. -/
theorem aggregate (A : Averages μ F C ε D) (hk : 1 ≤ κ) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hg : 0 < γ) (hB : 0 ≤ B)
    (local_bound : ∀ ε m k e b u, 0 ≤ ε → FibreBounds F C ε m k e b u →
      m ≤ factor κ * k + γ * e + B * (ε*b + u)) :
    (∫ y, A.mixed y ∂μ) ≤ (2*factor κ + γ*C + 2*B*C*ε) * D := by
  have hk' := A.integrable_k.const_mul (factor κ)
  have he' := A.integrable_e.const_mul γ
  have hb' := A.integrable_b.const_mul ε
  have hu' := A.integrable_u
  have herr := (hb'.add hu').const_mul B
  have ha := integral_mono_ae A.integrable_m ((hk'.add he').add herr)
    (A.fibres.mono fun _ hy => local_bound _ _ _ _ _ _ he hy)
  rw [integral_add' (hk'.add he') herr, integral_add' hk' he', integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add' hb' hu', integral_const_mul] at ha
  have hs : ε^2 ≤ ε := by nlinarith
  have hbu : ε * (∫ y, A.defect y ∂μ) + (∫ y, A.smoothing y ∂μ) ≤ 2*C*ε*D := by
    linarith only [mul_le_mul_of_nonneg_left A.raw_error he, A.smooth_error,
      mul_le_mul_of_nonneg_right hs (mul_nonneg hc hd)]
  linarith only [ha, mul_le_mul_of_nonneg_left A.goodcost (factor_bounds hk).1,
    mul_le_mul_of_nonneg_left A.energy_bound hg.le, mul_le_mul_of_nonneg_left hbu hB]

end Round

end MarkedFibres
