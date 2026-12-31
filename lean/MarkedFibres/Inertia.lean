-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating a symmetric form at the first zero of a cluster

At a first crossing the positive index cannot grow. Split off the old
positive space. Every kernel vector admits a correction in that space
with nonpositive value of the perturbed form. The cost of this correction
is quadratic, so the two-sided derivative on the kernel vanishes.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

namespace Inertia
open Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

/-- An m-dimensional uniformly positive space at zero, and nonpositive
spaces of codimension m along the first crossing curve. -/
structure First (Q : ℝ → Form E) where
  P : Submodule ℝ E
  c : ℝ
  positive : 0 < c
  coercive : ∀ y ∈ P, c*‖y‖^2 ≤ Q 0 y y
  index : ∀ᶠ s in 𝓝 (0:ℝ), ∃ N : Submodule ℝ E,
    finrank ℝ P + finrank ℝ N = finrank ℝ E ∧ ∀ z ∈ N, Q s z z ≤ 0
  symmetric : ∀ s x y, Q s x y = Q s y x
  variation : ∃ L : ℝ, ∀ᶠ s in 𝓝 (0:ℝ), ∀ x y,
    |Q s x y - Q 0 x y| ≤ L * |s| * ‖x‖ * ‖y‖

variable {Q : ℝ → Form E}
namespace First
variable (A : First Q)

theorem stable : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y ∈ A.P, (A.c/2)*‖y‖^2 ≤ Q s y y := by
  obtain ⟨L,hL⟩ := A.variation
  have hh : Tendsto (fun s : ℝ => L * |s|) (𝓝 0) (𝓝 0) := by
    have H : Continuous (fun s : ℝ => L * |s|) := continuous_const.mul continuous_id.abs
    simpa using (H.tendsto (0 : ℝ))
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos A.positive)), hL] with s hs hv y hy
  have hd : L * |s| ≤ A.c/2 := le_of_lt hs
  linarith only [A.coercive y hy, (abs_le.mp (hv y y)).1,
    mul_le_mul_of_nonneg_right hd (sq_nonneg ‖y‖)]

variable [FiniteDimensional ℝ E]

theorem correction : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x, ∃ y ∈ A.P, Q s (x+y) (x+y) ≤ 0 := by
  filter_upwards [A.stable, A.index] with s hs hn x
  obtain ⟨N, hdim, hN⟩ := hn
  have hd : Disjoint A.P N := by
    apply Submodule.disjoint_def.mpr
    intro z hz hz'
    by_contra hne
    exact not_lt_of_ge ((hs z hz).trans (hN z hz'))
      (mul_pos (half_pos A.positive) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  have htop : A.P ⊔ N = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hh := Submodule.finrank_sup_add_finrank_inf_eq A.P N
    rw [hd.eq_bot, finrank_bot, add_zero, hdim] at hh
    exact hh
  obtain ⟨p,hp,z,hz,he⟩ := Submodule.mem_sup.mp
    (show x ∈ A.P ⊔ N by rw [htop]; exact Submodule.mem_top)
  refine ⟨-p, A.P.neg_mem hp, ?_⟩
  rw [← he, add_comm p z, add_neg_cancel_right]
  exact hN z hz

omit [FiniteDimensional ℝ E] in
include A in
theorem cross_term (x : E) (hx : ∀ z, Q 0 x z = 0) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, |Q s x y| ≤ C*|s| * ‖y‖ := by
  obtain ⟨C,hC⟩ := A.variation
  refine ⟨C*‖x‖, ?_⟩
  filter_upwards [hC] with s hs y
  have ht := hs x y
  rw [hx, sub_zero] at ht
  linarith only [ht]

include A in
theorem quadratic (x : E) (hx : ∀ z, Q 0 x z = 0) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝 (0:ℝ), Q s x x ≤ K*s^2 := by
  obtain ⟨C,hc⟩ := A.cross_term x hx
  let a := A.c/2
  have ha : 0 < a := half_pos A.positive
  refine ⟨C^2 / a, ?_⟩
  filter_upwards [hc, A.stable, A.correction] with s hs hp hcorr
  obtain ⟨y,hy,he⟩ := hcorr x
  rw [map_add, map_add (Q s)] at he
  change Q s x x + Q s y x + (Q s x y + Q s y y) ≤ 0 at he
  rw [A.symmetric s y x] at he
  have h1 : Q s x x + a*‖y‖^2 ≤ 2*C*|s| * ‖y‖ := by
    unfold a
    linarith only [he, (abs_le.mp (hs y)).1, hp y hy]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).mpr
  have h2 := sq_nonneg (a*‖y‖ - C*|s|)
  have h3 := congrArg (fun r => C^2*r) (sq_abs s)
  linarith only [mul_le_mul_of_nonneg_left h1 ha.le, h2, h3]

include A in
theorem diagonal {x : E} (hx : ∀ z, Q 0 x z = 0) {D : ℝ}
    (hd : HasDerivAt (fun s => Q s x x) D 0) : D = 0 := by
  obtain ⟨K,hK⟩ := A.quadratic x hx
  have he : IsLocalMax (fun s => Q s x x - K*s^2) 0 := by
    filter_upwards [hK] with s hs
    simpa only [hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, sub_nonpos] using hs
  have hh := he.hasDerivAt_eq_zero (hd.sub (((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul K))
  simpa using hh

end First
end Inertia

end MarkedFibres
