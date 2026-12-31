-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Inertia
public import MarkedFibres.JacobiBound
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The crossing speed matrix for a cluster of repeated zeros -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace

namespace Inertia

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : ℝ → Form E}

def KernelAtZero (Q : ℝ → Form E) (x : E) : Prop := ∀ z, Q 0 x z = 0

theorem First.polarize (A : First Q) {x y : E} (hx : KernelAtZero Q x) (hy : KernelAtZero Q y)
    {a b c : ℝ} (hxx : HasDerivAt (fun s => Q s x x) a 0)
    (hyy : HasDerivAt (fun s => Q s y y) b 0)
    (hxy : HasDerivAt (fun s => Q s x y) c 0) : c = 0 := by
  have hz : KernelAtZero Q (x+y) := by
    intro z
    rw [map_add]
    change Q 0 x z + Q 0 y z = 0
    rw [hx, hy, add_zero]
  have he : (fun s => Q s (x+y) (x+y)) =
      (fun s => Q s x x + Q s x y + (Q s x y + Q s y y)) := by
    funext s
    rw [map_add, map_add (Q s)]
    change Q s x x + Q s y x + (Q s x y + Q s y y) = _
    rw [A.symmetric s y x]
  have hh : HasDerivAt (fun s => Q s (x+y) (x+y)) (a+c+(c+b)) 0 := by
    rw [he]
    exact (hxx.add hxy).add (hxy.add hyy)
  linarith only [A.diagonal hx hxx, A.diagonal hy hyy, A.diagonal hz hh]

theorem tied {f g : ℝ → ℝ} {u v : ℝ} (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0)
    (hle : ∀ t, f t ≤ g t) (he : f 0 = g 0) : u = v := by
  have hm : IsLocalMax (fun t => f t - g t) 0 :=
    Eventually.of_forall fun t => by simp only [he, sub_self, sub_nonpos, hle]
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hf.sub hg))

end Inertia

namespace Energy
namespace Family
open Inertia
variable {n : ℕ} {α : ℝ}

/-- Q(s,t) is the form in the source basis, with s the source shift and
t absolute target time. The partial derivatives below come from the
symplectic variation in s and the Jacobi equation in t. -/
structure Variation (F : Family (Vec n) n α) (W : Mat n) (D : Fin n → ℝ) where
  root : Fin n → ℝ → ℝ
  Q : ℝ × ℝ → Form (Vec n)
  roots : ∀ i, root i 0 = F.time i
  ordered : ∀ t, Monotone (fun i => root i t)
  deriv : ∀ i, HasDerivAt (root i) (D i) 0
  first : ∀ i, ∃ k, F.time k = F.time i ∧
    Nonempty (First (fun s => Q (s,root k s)))
  kernel : ∀ i z, Q (0,F.time i) (column W i) z = 0
  partials : ∀ i j, F.time i = F.time j → ∃ L : ℝ × ℝ →L[ℝ] ℝ,
    HasFDerivAt (fun p => Q p (column W i) (column W j)) L (0,F.time i) ∧
    L (1,0) = -⟪column W i,column W j⟫ ∧
    L (0,1) = ⟪F.V i (F.time i), F.V j (F.time j)⟫

namespace Variation
variable {F : Family (Vec n) n α} {W : Mat n} {D : Fin n → ℝ}
  (A : Variation F W D)

include A in
theorem same {i j : Fin n} (he : F.time i = F.time j) : D i = D j := by
  rcases le_total i j with h | h
  · exact tied (A.deriv i) (A.deriv j) (fun t => A.ordered t h) (by rw [A.roots, A.roots, he])
  exact (tied (A.deriv j) (A.deriv i) (fun t => A.ordered t h) (by rw [A.roots, A.roots, he])).symm

theorem along {i j k : Fin n} (he : F.time i = F.time j) (hk : F.time k = F.time i) :
    HasDerivAt (fun s => A.Q (s,A.root k s) (column W i) (column W j))
      (-⟪column W i,column W j⟫ + D k * ⟪F.V i (F.time i), F.V j (F.time j)⟫) 0 := by
  obtain ⟨L,hL,h1,h2⟩ := A.partials i j he
  have ht : HasDerivAt (fun s => (s,A.root k s)) (1,D k) 0 := (hasDerivAt_id' _).prodMk (A.deriv k)
  have hp : L (1,D k) =
      -⟪column W i,column W j⟫ + D k * ⟪F.V i (F.time i), F.V j (F.time j)⟫ := by
    rw [show ((1,D k) : ℝ × ℝ) = (1,0) + D k • (0,1) by ext <;> simp,
      map_add, map_smul, h1, h2, smul_eq_mul]
  rw [← hp]
  rw [← hk, ← A.roots k] at hL
  exact hL.comp_hasDerivAt 0 ht

include A in
theorem speeds (hD : ∀ i, 0 < D i)
    (hw : ∀ i j, F.time i = F.time j →
      ⟪column W i,column W j⟫ = if i = j then 1 else 0) : F.Speeds D := by
  intro i j he
  obtain ⟨k,hk,⟨hfirst⟩⟩ := A.first i
  have hker (m : Fin n) (hm : F.time k = F.time m) :
      KernelAtZero (fun s => A.Q (s,A.root k s)) (column W m) := by
    intro z
    change A.Q (0,A.root k 0) (column W m) z = 0
    rw [A.roots k, hm, A.kernel]
  have hh := hfirst.polarize (hker i hk) (hker j (hk.trans he))
    (A.along rfl hk) (A.along rfl (hk.trans he)) (A.along he hk)
  rw [A.same hk, hw i j he] at hh
  apply mul_left_cancel₀ (hD i).ne'
  split
  next h =>
    rw [ite_eq_left h] at hh
    rw [mul_inv_cancel₀ (hD i).ne']
    linarith
  next h =>
    rw [ite_eq_right h] at hh
    rw [mul_zero]
    linarith

end Variation
end Family
end Energy

end MarkedFibres
