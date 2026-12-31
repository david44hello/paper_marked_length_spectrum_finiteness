-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terminal position and velocity bounds for delayed columns -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace

namespace Energy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b α : ℝ} {J : ℝ → E}

/-- The scalar pairing h remains continuous even though the velocity
can jump where a new kernel block is inserted. -/
structure Broken (a b α : ℝ) (J : ℝ → E) where
  bad : Finset ℝ
  h : ℝ → ℝ
  start : J a = 0
  initial : h a = 0
  position : ContinuousOn J (Icc a b)
  pairing : ContinuousOn h (Icc a b)
  regular : ∀ t ∈ Ioo a b, t ∉ bad → ∃ V e,
    HasDerivAt J V t ∧ HasDerivAt h e t ∧ ‖V‖^2 + α^2 * ‖J t‖^2 ≤ e ∧ h t = ⟪J t,V⟫

namespace Broken
variable (B : Broken a b α J)

theorem compare (ha : 0 < α) {t : ℝ} (ht : a < t) (hb : t ≤ b) :
    α*cosh (α*(t-a))/comparisonLength a α t * ‖J t‖^2 ≤ B.h t := by
  refine transverse B.bad ht ha J B.h (B.position.mono (Icc_subset_Icc_right hb))
    (B.pairing.mono (Icc_subset_Icc_right hb)) (by rw [B.start]; simp) B.initial.ge ?_
  intro u hu hn
  obtain ⟨V,e,hV,he,hl,_⟩ := B.regular u ⟨hu.1,hu.2.trans_le hb⟩ hn
  exact ⟨V,e,hV,he,hl⟩

include B in
theorem growth (ha : 0 < α) (hab : a < b) {v : E}
    (hv : HasDerivWithinAt J v (Ioi a) a) :
    ‖v‖ / α * comparisonLength a α b ≤ ‖J b‖ := by
  have hl := length_pos ha hab
  have hh : ‖v‖^2 / α^2 ≤ ‖J b‖^2 / comparisonLength a α b ^ 2 := by
    apply le_of_tendsto (initial_ratio ha B.start hv)
    filter_upwards [Ioc_mem_nhdsGT hab] with s hs
    apply ratio_mono ha B.bad B.position _ hs.1 hs.2
    intro t ht hn
    obtain ⟨V,e,hV,_,_,he⟩ := B.regular t ht hn
    exact ⟨V,hV, (B.compare ha ht.1 ht.2.le).trans_eq he⟩
  rw [← div_pow, ← div_pow] at hh
  exact (le_div_iff₀ hl).mp (le_of_sq_le_sq hh (by positivity))

theorem terminal (ha : 0 < α) (hab : a < b) {v : E}
    (hv : HasDerivWithinAt J v (Ioi a) a) :
    ‖J b‖ * (‖v‖ * cosh (α*(b-a))) ≤ B.h b := by
  have hl := length_pos ha hab
  have hh := B.growth ha hab hv
  have hk : ‖v‖ * cosh (α*(b-a)) ≤
      α*cosh (α*(b-a))/comparisonLength a α b * ‖J b‖ := by
    calc
      _ = α*cosh (α*(b-a))/comparisonLength a α b * (‖v‖/α*comparisonLength a α b) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh
        (div_nonneg (mul_nonneg ha.le (cosh_pos _).le) hl.le)
  linarith only [mul_le_mul_of_nonneg_left hk (norm_nonneg (J b)), B.compare ha hab le_rfl]

end Broken

/-- A curvature lower bound in the Jacobi equation implies the
differential inequality used above. -/
theorem jacobi_pairing {t : ℝ} {V : ℝ → E} {F : E}
    (hp : HasDerivAt J (V t) t) (hv : HasDerivAt V F t)
    (hc : α^2 * ‖J t‖^2 ≤ ⟪J t,F⟫) :
    ∃ e, HasDerivAt (fun s => ⟪J s,V s⟫) e t ∧ ‖V t‖^2 + α^2 * ‖J t‖^2 ≤ e := by
  refine ⟨_, HasDerivAt.inner ℝ hp hv, ?_⟩
  rw [real_inner_self_eq_norm_sq]
  linarith

end Energy

end MarkedFibres
