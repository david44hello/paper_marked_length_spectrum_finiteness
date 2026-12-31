-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.MatrixVolume
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! # Elimination within the two crossing lists

Each column is changed by adding later columns on its own side.
The mixed entries of the pairing may be large. Only their symmetric
part needs to vanish.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open Matrix
open scoped Matrix
namespace Energy

variable {n : ℕ}

abbrev Coeff (n : ℕ) := Fin n → ℝ

def pairing (M : Mat n) (x y : Coeff n) := x ⬝ᵥ (M *ᵥ y)

def supported (side : Fin n → Bool) (s : Bool) (x : Coeff n) : Prop :=
  ∀ j, side j ≠ s → x j = 0

def Tail (side : Fin n → Bool) (i : Fin n) (x : Coeff n) : Prop :=
  x i = 1 ∧ supported side (side i) x ∧ ∀ j, j < i → x j = 0

def later (side : Fin n → Bool) (i : Fin n) : Submodule ℝ (Coeff n) where
  carrier := {x | ∀ j, j ≤ i ∨ side j ≠ side i → x j = 0}
  add_mem' := by
    intro x y hx hy j hj
    rw [Pi.add_apply, hx j hj, hy j hj, add_zero]
  zero_mem' := by intro j _; rfl
  smul_mem' := by
    intro c x hx j hj
    rw [Pi.smul_apply, hx j hj, smul_zero]

def symmetric (M : Mat n) : LinearMap.BilinForm ℝ (Coeff n) :=
  M.toBilin' + M.toBilin'.flip

theorem symmetric_apply (M : Mat n) (x y : Coeff n) :
    symmetric M x y = pairing M x y + pairing M y x := by
  change M.toBilin' x y + M.toBilin' y x = _
  rw [toBilin'_apply', toBilin'_apply']
  rfl

theorem triangular_column {M : Mat n} {side : Fin n → Bool}
    (hp : ∀ s x, supported side s x → x ≠ 0 → 0 < pairing M x x) (i : Fin n) :
    ∃ y, Tail side i y ∧ ∀ x ∈ later side i, symmetric M x y = 0 := by
  let W := later side i
  have hsym : (symmetric M).IsSymm := by
    constructor
    intro x y
    rw [symmetric_apply, symmetric_apply, add_comm]
  have hd : Disjoint W ((symmetric M).orthogonal W) := by
    rw [Submodule.disjoint_def]
    intro x hx hxo
    by_contra hn
    have hz : symmetric M x x = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp hxo x hx
    rw [symmetric_apply] at hz
    have hs : supported side (side i) x := fun j h => hx j (Or.inr h)
    linarith [hp _ x hs hn]
  have hcomp := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hsym.isRefl).mpr hd
  have hu : Pi.single i (1:ℝ) ∈ W ⊔ (symmetric M).orthogonal W := by
    rw [hcomp.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hu
  refine ⟨y, ?_, LinearMap.BilinForm.mem_orthogonal_iff.mp hy⟩
  have hval (j) (hj : j ≤ i ∨ side j ≠ side i) : y j = (Pi.single i (1:ℝ) : Coeff n) j := by
    simpa only [Pi.add_apply, hx j hj, zero_add] using congrFun he j
  refine ⟨by rw [hval i (Or.inl le_rfl), Pi.single_eq_same], ?_, ?_⟩
  · intro j hj
    rw [hval j (Or.inr hj), Pi.single_eq_of_ne (ne_of_apply_ne side hj)]
  · intro j hj
    rw [hval j (Or.inl hj.le), Pi.single_eq_of_ne hj.ne]

theorem eliminate {M : Mat n} {side : Fin n → Bool}
    (hp : ∀ s x, supported side s x → x ≠ 0 → 0 < pairing M x x)
    (hcross : ∀ i j x y, side i ≠ side j → Tail side i x → Tail side j y →
      pairing M x y + pairing M y x = 0) :
    ∃ W : Mat n, W.det = 1 ∧ (∀ i, Tail side i (W.col i)) ∧
      ∀ i j, i ≠ j → pairing M (W.col i) (W.col j) + pairing M (W.col j) (W.col i) = 0 := by
  choose v hv ho using triangular_column hp
  let W : Mat n := Matrix.of (fun i j => v j i)
  have hl : W.IsLowerTriangular := fun i j hij => (hv j).2.2 i hij
  have hd : W.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular W hl]
    exact Finset.prod_eq_one (fun i _ => (hv i).1)
  have hm (i j) (h : i < j) (hs : side i = side j) :
      pairing M (v j) (v i) + pairing M (v i) (v j) = 0 := by
    rw [← symmetric_apply]
    apply ho
    intro k hk
    rcases hk with hk | hk
    · exact (hv j).2.2 k (hk.trans_lt h)
    exact (hv j).2.1 k (by rwa [← hs])
  refine ⟨W, hd, hv, ?_⟩
  intro i j hne
  by_cases hs : side i = side j
  · rcases lt_or_gt_of_ne hne with h | h
    · rw [add_comm]
      exact hm i j h hs
    exact hm j i h hs.symm
  exact hcross i j _ _ hs (hv i) (hv j)

end Energy

end MarkedFibres
