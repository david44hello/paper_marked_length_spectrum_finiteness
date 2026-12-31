-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Covers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite distances and the visual kernel at infinity -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

/-- Exponential kernel, including its nonzero finite diagonal. -/
def kernel (o x y : P.X) : ℝ := exp (-gromovProduct o x y)

/-- Metric Busemann function normalized to vanish at the initial foot. -/
def shift (o : P.X) (v : S) : ℝ := ⨅ n : ℕ, dist o (P.ray v n) - (n : ℝ)

/-- Exponential of the separation of two rays after removing their radial growth. -/
def separation (v w : S) : ℝ :=
  ⨅ n : ℕ, exp (dist (P.ray v n) (P.ray w n) / 2 - (n : ℝ))

/-- The ideal kernel with observer o. -/
def visual (o : P.X) (v w : S) : ℝ :=
  P.separation v w * exp (-((P.shift o v + P.shift o w) / 2))

/-- The cited endpoint identity [WP, §3, (4)] after exponentiation.
At equal directions both sides vanish. -/
def Matched : Prop :=
  ∀ v w, P.foot v = P.foot w → P.separation v w = Q.separation v w

/-- Strong hyperbolicity with parameter one [NS, Definition 4.1 and Theorem 5.1]. -/
def Strong : Prop :=
  ∀ o x y z, P.kernel o x z ≤ P.kernel o x y + P.kernel o y z

/-- Midpoint comparison along a geodesic in curvature at most minus one. -/
def Midpoint : Prop :=
  ∀ (o : P.X) (v : S) (n : ℕ),
    2 * cosh n * cosh (dist o (P.foot v)) ≤
      cosh (dist o (P.ray v n)) + cosh (dist o (P.ray (A.flip v) n))

theorem comm (o x y : P.X) : P.kernel o x y = P.kernel o y x := by
  rw [kernel, kernel, gromovProduct_comm]

theorem kernel_le_one (o x y : P.X) : P.kernel o x y ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (gromovProduct_nonneg o x y))

theorem shift_limit (o : P.X) (v : S) :
    Tendsto (fun n : ℕ => dist o (P.ray v n) - (n : ℝ)) atTop (𝓝 (P.shift o v)) := by
  apply tendsto_atTop_ciInf
  · intro n m hnm
    have ht := dist_triangle o (P.ray v n) (P.ray v m)
    rw [P.dist_ray_le v hnm] at ht
    dsimp
    linarith
  · refine ⟨-dist (P.foot v) o, ?_⟩
    rintro _ ⟨n, rfl⟩
    have ht := dist_triangle (P.foot v) o (P.ray v n)
    rw [P.dist_ray] at ht
    dsimp
    linarith

@[simp] theorem shift_self (v : S) : P.shift (P.foot v) v = 0 := by
  simp [shift]

theorem sep_anti (v w : S) :
    Antitone fun n : ℕ => exp (dist (P.ray v n) (P.ray w n) / 2 - (n : ℝ)) := by
  intro n m hnm
  apply exp_le_exp.mpr
  have ht := dist_triangle4 (P.ray v m) (P.ray v n) (P.ray w n) (P.ray w m)
  rw [dist_comm (P.ray v m) (P.ray v n), P.dist_ray_le v hnm, P.dist_ray_le w hnm] at ht
  linarith

theorem sep_floor (v w : S) (n : ℕ) :
    P.separation v w ≤ exp (dist (P.ray v n) (P.ray w n) / 2 - (n : ℝ)) :=
  ciInf_le (show BddBelow (Set.range (fun m : ℕ =>
      exp (dist (P.ray v m) (P.ray w m) / 2 - (m : ℝ)))) from
    ⟨0, by rintro _ ⟨k, rfl⟩; exact exp_nonneg _⟩) n

theorem sep_limit (v w : S) :
    Tendsto (fun n : ℕ => exp (dist (P.ray v n) (P.ray w n) / 2 - (n : ℝ)))
      atTop (𝓝 (P.separation v w)) := by
  refine tendsto_atTop_ciInf (P.sep_anti v w) ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact exp_nonneg _

theorem sep_opposite (v : S) : P.separation v (A.flip v) = 1 := by
  simp [separation, P.opposite, mul_div_cancel_left₀]

theorem kernel_limit (o : P.X) (v w : S) :
    Tendsto (fun n => P.kernel o (P.ray v n) (P.ray w n)) atTop (𝓝 (P.visual o v w)) := by
  have h := (P.sep_limit v w).mul
    ((((P.shift_limit o v).add (P.shift_limit o w)).div_const 2).neg.rexp)
  refine h.congr (fun n => ?_)
  rw [kernel, gromovProduct_eq, ← exp_add]
  congr 1
  ring

theorem visual_comm (o : P.X) (v w : S) : P.visual o v w = P.visual o w v := by
  refine tendsto_nhds_unique (P.kernel_limit o v w) ?_
  exact (P.kernel_limit o w v).congr (fun _ => P.comm _ _ _)

theorem visual_le_one (o : P.X) (v w : S) : P.visual o v w ≤ 1 :=
  le_of_tendsto (P.kernel_limit o v w) (Eventually.of_forall fun _ => P.kernel_le_one _ _ _)

theorem visual_triangle (h : P.Strong) (o : P.X) (v w u : S) :
    P.visual o v u ≤ P.visual o v w + P.visual o w u :=
  le_of_tendsto_of_tendsto' (P.kernel_limit o v u)
    ((P.kernel_limit o v w).add (P.kernel_limit o w u)) (fun _ => h _ _ _ _)

theorem shifts_nonneg (o : P.X) (v : S) : 0 ≤ P.shift o v + P.shift o (A.flip v) := by
  have h := P.visual_le_one o v (A.flip v)
  rw [visual, P.sep_opposite, one_mul, exp_le_one_iff] at h
  linarith

theorem two_base (h : P.Matched Q) (o : Q.X) (v w : S) (hvw : P.foot v = P.foot w) :
    P.separation v w = Q.visual o v w * exp ((Q.shift o v + Q.shift o w) / 2) := by
  rw [h v w hvw, visual, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem sep_le_kernel (x : P.X) (v w : S) (hv : P.foot v = x) (hw : P.foot w = x) (n : ℕ) :
    P.separation v w ≤ P.kernel x (P.ray v n) (P.ray w n) := by
  have hv' := P.dist_ray v n
  have hw' := P.dist_ray w n
  rw [hv] at hv'
  rw [hw] at hw'
  rw [kernel, gromovProduct_eq, hv', hw']
  convert P.sep_floor v w n using 2
  ring

theorem decay (C : ℝ) :
    Tendsto (fun n : ℕ => exp (C - (n : ℝ))) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, sub_eq_add_neg, Real.exp_add, mul_zero] using h.const_mul (exp C)

theorem scaled_cosh_limit (o : P.X) (v : S) :
    Tendsto (fun n : ℕ => 2 * cosh (dist o (P.ray v n)) * exp (-(n : ℝ))) atTop
      (𝓝 (exp (P.shift o v))) := by
  have hm : Tendsto (fun n : ℕ => exp (-dist o (P.ray v n) - (n : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (decay 0)
      (fun _ => exp_nonneg _) ?_
    intro n
    exact exp_le_exp.mpr (sub_le_sub_right (neg_nonpos.mpr dist_nonneg) _)
  have ht := ((P.shift_limit o v).rexp.add hm)
  rw [add_zero] at ht
  refine ht.congr (fun n => ?_)
  rw [cosh_eq, sub_eq_add_neg, exp_add, sub_eq_add_neg, exp_add]
  ring

/-- Pass the finite midpoint comparison to infinity without dividing by a
possibly vanishing ideal kernel. -/
theorem pole (h : P.Midpoint) (o : P.X) (v : S) :
    2 * cosh (dist o (P.foot v)) ≤ exp (P.shift o v) + exp (P.shift o (A.flip v)) := by
  refine ge_of_tendsto ((P.scaled_cosh_limit o v).add (P.scaled_cosh_limit o (A.flip v))) ?_
  filter_upwards with n
  have he : 1 ≤ 2 * cosh (n : ℝ) * exp (-(n : ℝ)) := by
    rw [cosh_eq, show 2 * ((exp (n : ℝ) + exp (-(n : ℝ))) / 2) =
        exp (n : ℝ) + exp (-(n : ℝ)) by ring, add_mul, ← exp_add, add_neg_cancel, exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  have h1 := mul_le_mul_of_nonneg_right he (cosh_pos (dist o (P.foot v))).le
  have h2 := mul_le_mul_of_nonneg_right (h o v n) (exp_pos (-(n : ℝ))).le
  linarith only [h1, h2]

end Cover
end MarkedFibres
