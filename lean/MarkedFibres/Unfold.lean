-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Radius
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Density on the cover implies a positive mean on the quotient -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

open MeasureTheory
open scoped ENNReal

/-- Rebase a matched ideal endpoint. The Busemann cocycle on the
source changes the shift by at most the displacement of the base. -/
def Rebase : Prop :=
  ∀ x y : P.X, ∀ v, P.foot v = x → ∃ w, P.foot w = y ∧
    ∀ o, Q.shift o v ≤ Q.shift o w + dist x y

variable {P Q} {H D δ s : ℝ}

theorem Fibres.radius_change (h : P.Fibres Q H) (hb : P.Rebase Q) (x y : P.X) :
    P.radius Q x ≤ P.radius Q y + dist x y := by
  obtain ⟨v, hv⟩ := P.onto x
  have : Nonempty Q.X := ⟨Q.foot v⟩
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro o
  rw [sub_le_iff_le_add]
  apply (h.radius_le x o).trans
  apply csSup_le (show (P.shifts Q x o).Nonempty from ⟨_, v, hv, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw, hwu⟩ := hb x y u hu
  exact (hwu o).trans (add_le_add_left (h.shift_bound o hw) _)

def gapScale (δ : ℝ) : ℝ := log (cosh (δ/2))/2

theorem gapScale_pos (hd : 0 < δ) : 0 < gapScale δ :=
  half_pos (log_pos (one_lt_cosh.mpr (by positivity)))

theorem DenseLarge.subball (h : P.DenseLarge Q δ D) (hd : 0 < δ)
    (hc : P.Comparison Q H) (hb : P.Rebase Q) (x : P.X) :
    ∃ y, ball y (gapScale δ) ⊆ ball x (D + gapScale δ) ∧
      ∀ z ∈ ball y (gapScale δ), gapScale δ ≤ P.radius Q z := by
  obtain ⟨v, w, he, hl, hx⟩ := h x
  refine ⟨P.foot v, ?_, ?_⟩
  · intro z hz
    exact mem_ball'.mpr ((dist_triangle _ (P.foot v) _).trans_lt
      (add_lt_add_of_le_of_lt hx (mem_ball'.mp hz)))
  intro z hz
  have h1 := hc.diameter.large_radius hc.midpoint hd he hl
  have h2 := hc.diameter.radius_change hb (P.foot v) z
  have h3 := mem_ball'.mp hz
  unfold gapScale at *
  linarith

theorem DenseLarge.local_integral [MeasurableSpace P.X] [BorelSpace P.X]
    {ν : Measure P.X} {L : ℝ} (h : P.DenseLarge Q δ D) (hd : 0 < δ)
    (hc : P.Comparison Q H) (hb : P.Rebase Q)
    (hvol : ∀ y, L ≤ ν.real (ball y (gapScale δ))) (x : P.X)
    (hfin : ν (ball x (D + gapScale δ)) ≠ ∞)
    (hi : IntegrableOn (P.radius Q) (ball x (D + gapScale δ)) ν) :
    gapScale δ * L ≤ ∫ z in ball x (D + gapScale δ), P.radius Q z ∂ν := by
  obtain ⟨y, hy, hr⟩ := h.subball hd hc hb x
  have hfn := ne_top_of_le_ne_top hfin (measure_mono hy)
  have hlo := setIntegral_ge_of_const_le_real measurableSet_ball hfn hr (hi.mono_set hy)
  apply (mul_le_mul_of_nonneg_left (hvol y) (gapScale_pos hd).le).trans
  apply hlo.trans
  exact setIntegral_mono_set hi (Eventually.of_forall (fun z => hc.diameter.radius_nonneg z))
    (Eventually.of_forall (fun _ hz => hy hz))

end Cover

open MeasureTheory

/-- A symmetric integration kernel on the quotient. For a ball it is
the number of deck translates in that ball multiplied by the quotient
volume, since the outer integration uses probability measure. -/
theorem positive_mean {M : Type} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (W : M → M → ℝ) (r : M → ℝ) {U c : ℝ}
    (hu : 0 < U) (hr : 0 ≤ᵐ[μ] r) (hi : Integrable r μ)
    (hs : ∀ x y, W x y = W y x)
    (he : Integrable (Function.uncurry (fun x y => W x y * r y)) (μ.prod μ))
    (hl : ∀ x, c ≤ ∫ y, W x y * r y ∂μ)
    (hv : ∀ x, (∫ y, W x y ∂μ) ≤ U) :
    c / U ≤ ∫ x, r x ∂μ := by
  have h1 := integral_mono (integrable_const c) he.integral_prod_left hl
  rw [integral_const, probReal_univ, one_smul] at h1
  change c ≤ ∫ x, ∫ y, W x y * r y ∂μ ∂μ at h1
  rw [integral_integral_swap he] at h1
  have h2 : (∫ y, ∫ x, W x y * r y ∂μ ∂μ) ≤ ∫ y, U * r y ∂μ := by
    refine integral_mono_ae he.integral_prod_right (hi.const_mul _) ?_
    filter_upwards [hr] with y hy
    change (∫ x, W x y * r y ∂μ) ≤ U * r y
    rw [integral_mul_const]
    have hv' : (∫ x, W x y ∂μ) ≤ U := by simpa only [hs y] using hv y
    exact mul_le_mul_of_nonneg_right hv' hy
  rw [integral_const_mul] at h2
  rw [div_le_iff₀ hu, mul_comm]
  exact h1.trans h2

end MarkedFibres
