-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Growth of a transverse field after its first crossing -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace
namespace Energy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def comparisonLength (a α t : ℝ) := sinh (α*(t-a))

theorem length_deriv (a α t : ℝ) :
    HasDerivAt (comparisonLength a α) (α*cosh (α*(t-a))) t := by
  have ht := ((hasDerivAt_id' t).sub_const a).const_mul α
  unfold comparisonLength
  simpa only [mul_one, mul_comm] using ht.sinh

theorem length_pos {a α t : ℝ} (ha : 0 < α) (ht : a < t) :
    0 < comparisonLength a α t := sinh_pos_iff.mpr (mul_pos ha (sub_pos.mpr ht))

theorem initial_ratio {a α : ℝ} (ha : 0 < α) {J : ℝ → E} {v : E} (hz : J a = 0)
    (hv : HasDerivWithinAt J v (Ioi a) a) :
    Tendsto (fun t => ‖J t‖^2 / comparisonLength a α t ^ 2)
      (𝓝[>] a) (𝓝 (‖v‖^2 / α^2)) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (show a ∉ Ioi a from lt_irrefl a)).mp hv
  have h2 := (hasDerivAt_iff_tendsto_slope_left_right.mp (length_deriv a α a)).2
  simp only [sub_self, mul_zero, cosh_zero, mul_one] at h2
  refine ((h1.norm.pow 2).div (h2.pow 2) (pow_ne_zero _ ha.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t-a := sub_pos.mpr ht
  have hl := length_pos ha (show a < t from ht)
  have h0 : comparisonLength a α a = 0 := by simp [comparisonLength]
  change ‖slope J a t‖^2 / (slope (comparisonLength a α) a t)^2 =
    ‖J t‖^2 / comparisonLength a α t ^ 2
  simp only [slope_def_module, hz, h0, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hp, smul_eq_mul]
  field_simp

theorem ratio_mono {a b α : ℝ} (ha : 0 < α) (bad : Finset ℝ)
    {J : ℝ → E} (hc : ContinuousOn J (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → ∃ V, HasDerivAt J V t ∧
      α*cosh (α*(t-a))/comparisonLength a α t * ‖J t‖^2 ≤ ⟪J t,V⟫)
    {s : ℝ} (hs : a < s) (hb : s ≤ b) :
    ‖J s‖^2 / comparisonLength a α s ^ 2 ≤ ‖J b‖^2 / comparisonLength a α b ^ 2 := by
  let f := fun t => ‖J t‖^2 / comparisonLength a α t ^ 2
  have hl : Continuous (comparisonLength a α) :=
    continuous_iff_continuousAt.mpr (fun t => (length_deriv a α t).continuousAt)
  have hf : ContinuousOn f (Icc s b) :=
    ((hc.mono (Icc_subset_Icc_left hs.le)).norm.pow 2).div
      (hl.continuousOn.pow 2) fun _ ht => pow_ne_zero _ (length_pos ha (hs.trans_le ht.1)).ne'
  apply across bad hb hf
  intro t ht hn
  obtain ⟨V, hV, h⟩ := hd t ⟨hs.trans ht.1, ht.2⟩ hn
  have hp := length_pos ha (hs.trans ht.1)
  have h1 := HasDerivAt.inner ℝ hV hV
  simp_rw [real_inner_self_eq_norm_sq, real_inner_comm (J t) V] at h1
  refine ⟨_, h1.div ((length_deriv a α t).pow 2) (pow_ne_zero _ hp.ne'), ?_⟩
  apply div_nonneg _ (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h
  norm_num
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

end Energy

end MarkedFibres
