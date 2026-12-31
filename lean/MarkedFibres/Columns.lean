-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Delay
public import MarkedFibres.PairedVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terminal bounds for one side of the crossing list -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace
namespace Energy
namespace Family
variable {n : ℕ} {α t : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : Family E n α)

/-- Orthogonality of the initial velocities in a multiple block. -/
def Orthogonal : Prop :=
  ∀ i j, i ≠ j → F.time i = F.time j → ⟪F.V i (F.time i), F.V j (F.time j)⟫ = 0

def onesided (i : Fin n) (x : Coeff n) (t : ℝ) : Prop :=
  x i = 1 ∧ F.time i < t ∧ ∀ j, x j ≠ 0 → F.time i ≤ F.time j ∧ F.time j < t

theorem starts_zero {i : Fin n} {x : Coeff n} (h : F.onesided i x t) :
    F.pos x (F.time i) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hz : x j = 0
  · rw [hz, zero_smul]
  unfold delay
  split
  next hji => rw [le_antisymm (h.2.2 j hz).1 hji, F.vanish, smul_zero]
  rw [smul_zero]

theorem initial_component {i : Fin n} {x : Coeff n}
    (h : F.onesided i x t) (ho : F.Orthogonal) :
    ⟪F.vel x (F.time i), F.V i (F.time i)⟫ = ‖F.V i (F.time i)‖^2 := by
  rw [vel, sum_inner, Finset.sum_eq_single i]
  · simp [delay, h.1]
  · intro j _ hj
    by_cases hz : x j = 0
    · simp [hz]
    unfold delay
    split
    next hji =>
      have he := le_antisymm hji (h.2.2 _ hz).1
      rw [real_inner_smul_left]
      have he' := ho j i hj he
      rw [he] at he'
      rw [he', mul_zero]
    simp
  simp

theorem initial_lower {i : Fin n} {x : Coeff n}
    (h : F.onesided i x t) (ho : F.Orthogonal) :
    ‖F.V i (F.time i)‖ ≤ ‖F.vel x (F.time i)‖ := by
  have hl := real_inner_le_norm (F.vel x (F.time i)) (F.V i (F.time i))
  rw [F.initial_component h ho] at hl
  nlinarith [norm_nonneg (F.vel x (F.time i))]

def combine (A : Fin n → ℝ → E) (t : ℝ) (x : Coeff n) := ∑ j, x j • A j t

theorem final_combination (G : Fin n → ℝ → E) {i : Fin n} {x : Coeff n}
    (h : F.onesided i x t) :
    (∑ j, x j • delay (F.time j) (G j) t) = combine G t x := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : x j = 0
  · simp [hz]
  rw [delay, ite_eq_left (h.2.2 _ hz).2.le]

theorem final_bound {i : Fin n} {x : Coeff n} (h : F.onesided i x t)
    (ha : 0 < α) (ho : F.Orthogonal) (hn : 0 < ‖F.V i (F.time i)‖) :
    0 < ‖combine F.J t x‖ ∧
    ‖combine F.J t x‖ * (‖F.V i (F.time i)‖ * cosh (α*(t-F.time i))) ≤
      ⟪combine F.J t x, combine F.V t x⟫ := by
  have hv := F.initial_lower h ho
  let B := F.broken x t (F.starts_zero h)
  have hg := B.growth ha h.2.1 (F.right x (F.time i))
  have ht := B.terminal ha h.2.1 (F.right x (F.time i))
  have h1 : F.pos x t = combine F.J t x := F.final_combination F.J h
  have h2 : F.vel x t = combine F.V t x := F.final_combination F.V h
  rw [← h1, ← h2]
  refine ⟨lt_of_lt_of_le (mul_pos (div_pos (hn.trans_le hv) ha)
    (length_pos ha h.2.1)) hg, ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (cosh_pos _).le)
    (norm_nonneg _)).trans ht

/-- Reverse time on the whole family before applying the preceding argument. -/
def backward : Family E n α where
  time i := -F.time i
  J i u := F.J i (-u)
  V i u := -F.V i (-u)
  K u := F.K (-u)
  dJ i u := by simpa only [Function.comp_def, neg_one_smul] using
    (F.dJ i (-u)).scomp u (hasDerivAt_id' u).neg
  dV i u := by simpa only [Function.comp_def, neg_one_smul, neg_neg] using
    ((F.dV i (-u)).scomp u (hasDerivAt_id' u).neg).fun_neg
  curvature u := F.curvature (-u)
  symmetric i j u := by rw [inner_neg_right, inner_neg_right, F.symmetric]
  vanish i := by simp [F.vanish]

theorem back_orthogonal (ho : F.Orthogonal) : F.backward.Orthogonal := by
  intro i j h he
  simp only [backward, neg_inj] at he
  simpa only [backward, neg_neg, inner_neg_neg] using ho i j h he

theorem back_bound {i : Fin n} {x : Coeff n} (h : F.backward.onesided i x (-t))
    (ha : 0 < α) (ho : F.Orthogonal) (hn : 0 < ‖F.V i (F.time i)‖) :
    0 < ‖combine F.J t x‖ ∧
    ‖combine F.J t x‖ * (‖F.V i (F.time i)‖ * cosh (α*(t-F.time i))) ≤
      -⟪combine F.J t x, combine F.V t x⟫ := by
  have hhn : 0 < ‖F.backward.V i (F.backward.time i)‖ := by simpa [backward] using hn
  have hh := F.backward.final_bound h ha (F.back_orthogonal ho) hhn
  have he : combine F.backward.V (-t) x = -combine F.V t x := by
    simp [combine, backward, Finset.sum_neg_distrib]
  rw [he, inner_neg_right] at hh
  have hj : combine F.backward.J (-t) x = combine F.J t x := by simp [combine, backward]
  rw [hj] at hh
  simp only [backward, neg_neg, norm_neg] at hh
  rw [show α*(-t - -F.time i) = -(α*(t-F.time i)) by ring, cosh_neg] at hh
  exact hh
end Family
end Energy

end MarkedFibres
