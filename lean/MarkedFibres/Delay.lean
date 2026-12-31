-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Piecewise
public import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Starting each Jacobi field at its own crossing

A continuous position with a discontinuous velocity can still have a
continuous position-velocity pairing. Orthogonality at each crossing,
a consequence of the Lagrangian symmetry, is what is needed.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace
namespace Energy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {α : ℝ}

/-- Columns of normal Jacobi fields in a parallel orthonormal frame. -/
structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (α : ℝ) where
  time : Fin n → ℝ
  J : Fin n → ℝ → E
  V : Fin n → ℝ → E
  K : ℝ → E →ₗ[ℝ] E
  dJ : ∀ i t, HasDerivAt (J i) (V i t) t
  dV : ∀ i t, HasDerivAt (V i) (K t (J i t)) t
  curvature : ∀ t v, α^2 * ‖v‖^2 ≤ ⟪v,K t v⟫
  symmetric : ∀ i j t, ⟪J i t, V j t⟫ = ⟪J j t,V i t⟫
  vanish : ∀ i, J i (time i) = 0

def delay (a : ℝ) (f : ℝ → E) (t : ℝ) : E := if a ≤ t then f t else 0

omit [InnerProductSpace ℝ E] in
theorem delay_continuous {a : ℝ} {f : ℝ → E} (hc : Continuous f) (h : f a = 0) :
    Continuous (delay a f) := by
  apply continuous_piecewise (s := Ici a) (f := f) (g := fun _ => (0 : E))
    _ hc.continuousOn continuousOn_const
  simpa [frontier_Ici] using h

theorem delay_deriv {a t : ℝ} {f : ℝ → E} {v : E} (hf : HasDerivAt f v t) (h : t ≠ a) :
    HasDerivAt (delay a f) (if a ≤ t then v else 0) t := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_right (not_le.mpr h)]
    apply (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with s hs
    exact ite_eq_right (not_le.mpr hs)
  rw [ite_eq_left h.le]
  apply hf.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with s hs
  exact ite_eq_left (le_of_lt hs)

theorem delay_right {a t : ℝ} {f : ℝ → E} {v : E} (hf : HasDerivAt f v t) :
    HasDerivWithinAt (delay a f) (if a ≤ t then v else 0) (Ioi t) t := by
  by_cases h : t = a
  · subst a
    rw [ite_eq_left le_rfl]
    refine hf.hasDerivWithinAt.congr ?_ ?_
    · intro u hu
      exact ite_eq_left (le_of_lt (show t < u from hu))
    exact ite_eq_left (le_refl t)
  exact (delay_deriv hf h).hasDerivWithinAt

namespace Family
variable (F : Family E n α) (x : Fin n → ℝ)

def pos (t : ℝ) := ∑ i, x i • delay (F.time i) (F.J i) t

def vel (t : ℝ) := ∑ i, x i • delay (F.time i) (F.V i) t

def energy (t : ℝ) := ⟪F.pos x t, F.vel x t⟫

theorem cont_pos : Continuous (F.pos x) := by
  apply continuous_finsetSum
  intro i _
  exact (delay_continuous (continuous_iff_continuousAt.mpr fun t => (F.dJ i t).continuousAt)
    (F.vanish i)).const_smul _

theorem orthogonal (i : Fin n) : ⟪F.pos x (F.time i), F.V i (F.time i)⟫ = 0 := by
  rw [pos, sum_inner]
  apply Finset.sum_eq_zero
  intro j _
  unfold delay
  split
  · rw [real_inner_smul_left, F.symmetric j i, F.vanish, inner_zero_left, mul_zero]
  simp

theorem cont_energy : Continuous (F.energy x) := by
  have he : F.energy x = fun t => ∑ i, x i *
      delay (F.time i) (fun s => ⟪F.pos x s,F.V i s⟫) t := by
    funext t
    rw [energy, vel, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [delay, real_inner_smul_right]
    split <;> simp
  rw [he]
  apply continuous_finsetSum
  intro i _
  have hv := continuous_iff_continuousAt.mpr (fun t => (F.dV i t).continuousAt)
  exact continuous_const.mul (delay_continuous ((F.cont_pos x).inner hv) (F.orthogonal x i))

theorem right (a : ℝ) : HasDerivWithinAt (F.pos x) (F.vel x a) (Ioi a) a := by
  exact HasDerivWithinAt.fun_sum (A := fun i t => x i • delay (F.time i) (F.J i) t)
    (fun i _ => (delay_right (a := F.time i) (F.dJ i a)).const_smul (x i))

theorem regular (t : ℝ) (hn : ∀ i, t ≠ F.time i) :
    HasDerivAt (F.pos x) (F.vel x t) t ∧ HasDerivAt (F.vel x) (F.K t (F.pos x t)) t := by
  constructor
  · exact HasDerivAt.fun_sum (A := fun i s => x i • delay (F.time i) (F.J i) s)
      (fun i _ => (delay_deriv (F.dJ i t) (hn i)).const_smul (x i))
  rw [pos, map_sum]
  apply HasDerivAt.fun_sum (A := fun i s => x i • delay (F.time i) (F.V i) s)
  intro i _
  rw [map_smul]
  have he : F.K t (delay (F.time i) (F.J i) t) =
      if F.time i ≤ t then F.K t (F.J i t) else 0 := by unfold delay; split <;> simp
  rw [he]
  exact (delay_deriv (F.dV i t) (hn i)).const_smul (x i)

def broken {a : ℝ} (b : ℝ) (hz : F.pos x a = 0) : Broken a b α (F.pos x) where
  bad := Finset.univ.image F.time
  h := F.energy x
  start := hz
  initial := by rw [energy, hz, inner_zero_left]
  position := (F.cont_pos x).continuousOn
  pairing := (F.cont_energy x).continuousOn
  regular := by
    intro t _ hn
    obtain ⟨h1,h2⟩ := F.regular x t fun i hi => hn (Finset.mem_image.mpr ⟨i,
      Finset.mem_univ _, hi.symm⟩)
    obtain ⟨e, he, hb⟩ := jacobi_pairing h1 h2 (F.curvature _ _)
    exact ⟨_,e,h1,he,hb,rfl⟩

end Family
end Energy

end MarkedFibres
