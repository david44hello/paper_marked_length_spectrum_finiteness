-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A variational estimate for Jacobi fields with finitely many joins

The scalar h is the pairing of a field and its velocity. Its values
agree across a join if the added velocity is orthogonal to the old
field. A fixed scalar projection g need only vanish at the initial
endpoint. No differentiability of an ordered eigenvalue is used.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

namespace Energy

theorem across (bad : Finset ℝ) {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → ∃ r, HasDerivAt f r t ∧ 0 ≤ r) :
    f a ≤ f b := by
  classical
  induction bad using Finset.induction_on generalizing a b with
  | empty =>
    have hm : MonotoneOn f (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      · rw [interior_Icc]
        intro t ht
        obtain ⟨r, hr, _⟩ := hd t ht (by simp)
        exact hr.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        obtain ⟨r, hr, hh⟩ := hd t ht (by simp)
        rwa [hr.deriv]
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert c bad _ ih =>
    by_cases h : c ∈ Ioo a b
    · have hl := hc.mono (Icc_subset_Icc_right h.2.le)
      have hr := hc.mono (Icc_subset_Icc_left h.1.le)
      apply le_trans (ih h.1.le hl ?_) (ih h.2.le hr ?_)
      · intro t ht hn
        exact hd t ⟨ht.1, ht.2.trans h.2⟩ (by simp [ht.2.ne, hn])
      · intro t ht hn
        exact hd t ⟨h.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', hn])
    · apply ih hab hc
      intro t ht hn
      have ht' : t ≠ c := fun e => h (e ▸ ht)
      exact hd t ht (by simp [ht', hn])

/-- Completion of squares against the model field with the same final projection. -/
theorem comparison (bad : Finset ℝ) {a b α : ℝ} (hab : a < b) (ha : 0 < α)
    (g h : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hga : g a = 0) (hha : 0 ≤ h a)
    (der : ∀ t ∈ Ioo a b, t ∉ bad → ∃ v e,
      HasDerivAt g v t ∧ HasDerivAt h e t ∧ v^2 + α^2 * (g t)^2 ≤ e) :
    α * cosh (α*(b-a)) / sinh (α*(b-a)) * (g b)^2 ≤ h b := by
  let c := g b / sinh (α*(b-a))
  let u := fun t => c * sinh (α*(t-a))
  let w := fun t => c * α * cosh (α*(t-a))
  have du (t) : HasDerivAt u (w t) t := by
    have ht := ((hasDerivAt_id' t).sub_const a).const_mul α
    convert ht.sinh.const_mul c using 1
    unfold w
    ring
  have dw (t) : HasDerivAt w (α^2 * u t) t := by
    have ht := ((hasDerivAt_id' t).sub_const a).const_mul α
    convert ht.cosh.const_mul (c * α) using 1
    unfold u
    ring
  let f := fun t => h t - 2*w t*g t + w t*u t
  have uc : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have wc : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  have hc : ContinuousOn f (Icc a b) :=
    (hh.sub ((continuousOn_const.mul wc.continuousOn).mul hg)).add (wc.mul uc).continuousOn
  have hm : f a ≤ f b := by
    apply across bad hab.le hc
    intro t ht hn
    obtain ⟨v,e,hv,he,hl⟩ := der t ht hn
    refine ⟨_, (he.sub (((dw t).const_mul 2).mul hv)).add ((dw t).mul (du t)), ?_⟩
    linarith only [hl, sq_nonneg (v - w t), sq_nonneg (α*(g t-u t))]
  have hpos := sinh_pos_iff.mpr (mul_pos ha (sub_pos.mpr hab))
  have hua : u a = 0 := by simp [u]
  have hub : u b = g b := div_mul_cancel₀ _ hpos.ne'
  unfold f at hm
  rw [hga, hua, hub] at hm
  have hl : w b * g b ≤ h b := by linarith only [hm, hha]
  convert hl using 1
  unfold w c
  ring

open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem component_square {u : E} (hu : ‖u‖ = 1) (x : E) :
    ⟪x, u⟫^2 ≤ ‖x‖^2 := by
  have h := abs_real_inner_le_norm x u
  rw [hu, mul_one] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

/-- A field whose final value is orthogonal to its value at the initial
time. This includes directions perpendicular to all earlier columns. -/
theorem transverse (bad : Finset ℝ) {a b α : ℝ} (hab : a < b) (ha : 0 < α)
    (J : ℝ → E) (h : ℝ → ℝ) (hj : ContinuousOn J (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hja : ⟪J a, J b⟫ = 0) (hha : 0 ≤ h a)
    (der : ∀ t ∈ Ioo a b, t ∉ bad → ∃ V e,
      HasDerivAt J V t ∧ HasDerivAt h e t ∧ ‖V‖^2 + α^2 * ‖J t‖^2 ≤ e) :
    α * cosh (α*(b-a)) / sinh (α*(b-a)) * ‖J b‖^2 ≤ h b := by
  by_cases hz : J b = 0
  · have h1 : h a ≤ h b := by
      apply across bad hab.le hh
      intro t ht hn
      obtain ⟨V,e,_,he,hl⟩ := der t ht hn
      exact ⟨e, he, (by positivity : 0 ≤ ‖V‖^2 + α^2 * ‖J t‖^2).trans hl⟩
    simpa [hz] using hha.trans h1
  let u := ‖J b‖⁻¹ • J b
  have hp := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  let g := fun t => ⟪J t, u⟫
  have hg : ContinuousOn g (Icc a b) := hj.inner continuousOn_const
  have hga : g a = 0 := by simp [g, u, real_inner_smul_right, hja]
  have hgb : g b = ‖J b‖ := by
    simp only [g, u, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [← hgb]
  apply comparison bad hab ha g h hg hh hga hha
  intro t ht hn
  obtain ⟨V,e,hV,he,hl⟩ := der t ht hn
  have hgd : HasDerivAt g ⟪V,u⟫ t := by
    simpa only [inner_zero_right, zero_add] using HasDerivAt.inner ℝ hV (hasDerivAt_const t u)
  exact ⟨_, _, hgd, he, (add_le_add (component_square hu V)
    (mul_le_mul_of_nonneg_left (component_square hu (J t)) (sq_nonneg α))).trans hl⟩

end Energy

end MarkedFibres
