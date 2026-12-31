-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Determinant bound for a matrix with diagonal positive symmetric part -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open Matrix
open scoped Matrix
namespace Energy

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def column (M : Mat n) (i : Fin n) : Vec n := WithLp.toLp 2 (M.col i)

theorem norm_column (M : Mat n) (i : Fin n) : ‖column M i‖^2 = ∑ j, (M j i)^2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem hadamard (M : Mat n) : |M.det| ≤ ∏ i, ‖column M i‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hf : Fact (Module.finrank ℝ (Vec n) = n) := ⟨finrank_euclideanSpace_fin⟩
  have h := b.toBasis.orientation.abs_volumeForm_apply_le (column M)
  rw [b.toBasis.orientation.volumeForm_robust' b, Module.Basis.det_apply] at h
  have he : b.toBasis.toMatrix (column M) = M := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    rfl
  rwa [he] at h

theorem diagonal_energy {M : Mat n} {q : Fin n → ℝ}
    (hs : M + Mᵀ = diagonal q + diagonal q) (x : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ j, q j * (x j)^2 := by
  have he := congrArg (fun A : Mat n => x ⬝ᵥ (A *ᵥ x)) hs
  have ht : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
    rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  simp only [add_mulVec, dotProduct_add, ht] at he
  have hd : x ⬝ᵥ (diagonal q *ᵥ x) = ∑ j, q j * (x j)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  linarith only [he, hd]

theorem det_nonzero {M : Mat n} {q : Fin n → ℝ}
    (hs : M + Mᵀ = diagonal q + diagonal q) (hq : ∀ i, 0 < q i) : M.det ≠ 0 := by
  intro h
  obtain ⟨x, hn, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have he := diagonal_energy hs x
  rw [hx, dotProduct_zero] at he
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hq i).le (sq_nonneg (x i)))).mp he.symm
  apply hn
  funext i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (h0 i (Finset.mem_univ _))).resolve_left (hq i).ne')

/-- The inverse, scaled by the square roots of the two diagonal
weights, has columns of norm at most one. -/
theorem inverse_column {M : Mat n} {q : Fin n → ℝ}
    (hs : M + Mᵀ = diagonal q + diagonal q) (hq : ∀ i, 0 < q i) (i : Fin n) :
    ‖column (diagonal (fun j => √(q j)) * M⁻¹ * diagonal (fun j => √(q j))) i‖ ≤ 1 := by
  let x := M⁻¹.col i
  have hM := M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (det_nonzero hs hq))
  have hx : M *ᵥ x = Pi.single i 1 := by
    unfold x
    rw [← mulVec_single_one, mulVec_mulVec, hM, one_mulVec]
  have he := diagonal_energy hs x
  rw [hx, dotProduct_single, mul_one] at he
  have hi : q i * (x i)^2 ≤ x i := by
    apply le_trans _ he.ge
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hq j).le (sq_nonneg (x j)))
      (Finset.mem_univ i)
  have hle : q i * x i ≤ 1 := by
    by_contra! hbig
    have hp : 0 < x i := pos_of_mul_pos_right (by linarith : 0 < q i * x i) (hq i).le
    linarith only [hi, mul_lt_mul_of_pos_right hbig hp]
  apply le_of_sq_le_sq _ zero_le_one
  rw [norm_column, one_pow]
  refine le_trans (b := (∑ j, q j * (x j)^2) * q i) ?_ (by rw [← he, mul_comm]; exact hle)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_pow, mul_pow,
    sq_sqrt (hq i).le, sq_sqrt (hq j).le]
  exact le_rfl

theorem diagonal_lower {M : Mat n} {q : Fin n → ℝ}
    (hs : M + Mᵀ = diagonal q + diagonal q) (hq : ∀ i, 0 < q i) :
    (∏ i, q i) ≤ |M.det| := by
  let B := diagonal (fun j => √(q j))
  have hv := hadamard (B * M⁻¹ * B)
  have h : |(B * M⁻¹ * B).det| ≤ 1 := hv.trans
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => inverse_column hs hq i))
  have hb : |B.det| * |B.det| = ∏ i, q i := by
    unfold B
    rw [← sq, sq_abs, Matrix.det_diagonal, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => sq_sqrt (hq i).le
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_mul, abs_mul, abs_inv] at h
  rw [← hb]
  have hp := abs_pos.mpr (det_nonzero hs hq)
  apply (div_le_one hp).mp
  rw [div_eq_mul_inv]
  linarith only [h]

end Energy

end MarkedFibres
