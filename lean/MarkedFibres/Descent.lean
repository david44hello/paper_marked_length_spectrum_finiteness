-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Remainder
public import MarkedFibres.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equality at a = 0 and the neighbourhood criterion -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

open MeasureTheory Round Spectral

variable {V : Type} [MeasurableSpace V] [TopologicalSpace V]
  {μ : Measure V} [μ.IsOpenPosMeasure] {d : ℕ}

/-- Test the derivative of squared distance along paths of directions
starting at v. In geometric applications the squared derivative is bounded
by a nonnegative path factor times the curvature cost at a = 0. -/
def PathControl (q : V → ℝ) : Prop :=
  ∀ v w, P.foot v = P.foot w →
    ∃ (u : ℝ → S) (p : ℝ → V) (b : ℝ → ℝ),
      u 0 = v ∧ u 1 = w ∧ (∀ t, P.foot (u t) = P.foot v) ∧
      let f := fun t => dist (Q.foot v) (Q.foot (u t)) ^ 2
      Differentiable ℝ f ∧ ∀ t, deriv f t ^ 2 ≤ b t * q (p t)

omit [MeasurableSpace V] [TopologicalSpace V] in
theorem path_descent {q : V → ℝ} (h : P.PathControl Q q) (hz : ∀ x, q x = 0) :
    P.Descends Q := by
  apply (P.descends_iff Q).mpr
  intro v w hvw
  obtain ⟨u, p, b, hu, hw, _, hdiff, hspeed⟩ := h v w hvw
  let f := fun t : ℝ => dist (Q.foot v) (Q.foot (u t)) ^ 2
  have h0 (t) : deriv f t = 0 := by
    have hp : deriv f t ^ 2 ≤ b t * q (p t) := hspeed t
    rw [hz, mul_zero] at hp
    exact sq_eq_zero_iff.mp (le_antisymm hp (sq_nonneg _))
  have he := is_const_of_deriv_eq_zero hdiff h0 1 0
  simp only [hw, hu, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at he
  exact (sq_eq_zero_iff.mp he).le

/-- At scale a = 0 no transitivity argument is required. The curvature
term directly controls the vertical motion along every lifted fibre. -/
theorem zero_descent (M : Data μ d) (ht : M.TraceIdentity)
    (hq : Continuous M.q) (hp : P.PathControl Q M.q) (he : M.deficit = 0) :
    P.Descends Q :=
  P.path_descent Q hp (M.cost_zero ht he hq)

end Cover

open MeasureTheory Round Spectral
/-- Conditional angular criterion: given `M.TraceIdentity` (the integrated trace identity of
Section 9.1), `Continuous M.q`, `P.PathControl Q M.q`, and `Round.GeometricEstimates` at each
small scale `ε ∈ (0, 1]`, produces a uniform `δ > 0` with `P.Criterion Q δ`. -/
theorem angular_criterion {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {κ C : ℝ}
    (d : ℕ) (F : Sphere Z κ) (hk : 1 ≤ κ) (hc : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S}
      (P Q : Cover A) {V : Type} [MeasurableSpace V] [TopologicalSpace V]
      {μ : Measure V} [μ.IsOpenPosMeasure] (M : Data μ d),
      M.TraceIdentity → Continuous M.q → P.PathControl Q M.q →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → P.Fibres Q (ε/(10*(d+1 : ℝ))) →
        GeometricEstimates F C ε M.deficit) → P.Criterion Q δ := by
  obtain ⟨δ, hd, hb⟩ := Cover.reduce_uniform d F hk hc
  refine ⟨δ, hd, ?_⟩
  intro Γ S _ A P Q V _ _ μ _ M ht hq hp
  exact hb P Q M.deficit (M.remainder_bounds ht).1 (P.zero_descent Q M ht hq hp)

end MarkedFibres
