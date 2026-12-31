-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Triangular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A determinant comparison for two ordered lists -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open Matrix
open scoped Matrix
namespace Energy

variable {n : ℕ}

theorem rescale {side : Fin n → Bool} {M : Mat n}
    (ht : ∀ i x, Tail side i x → 0 < pairing M x x) (s : Bool) (x : Coeff n)
    (hs : supported side s x) (hne : x ≠ 0) : 0 < pairing M x x := by
  classical
  let A := Finset.univ.filter (fun i => x i ≠ 0)
  have hex : A.Nonempty := by
    by_contra he
    apply hne
    funext i
    exact Classical.byContradiction (fun hi => he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  let i := A.min' hex
  have hi : x i ≠ 0 := (Finset.mem_filter.mp (A.min'_mem hex)).2
  have hsi : side i = s := Classical.byContradiction fun h => hi (hs i h)
  have hy : Tail side i ((x i)⁻¹ • x) := by
    refine ⟨by simp [hi], ?_, ?_⟩
    · intro j hj
      simp [hs j (by rwa [← hsi])]
    intro j hj
    have hx : x j = 0 := by
      by_contra hh
      have : i ≤ j := A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      exact (not_le.mpr hj) this
    simp [hx]
  have hpos := ht _ _ hy
  unfold pairing at *
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq] at hpos
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

theorem congruence (M W : Mat n) (i j : Fin n) :
    (Wᵀ * M * W) i j = pairing M (W.col i) (W.col j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply']
  rfl

def image (Y : Mat n) (x : Coeff n) : Vec n := WithLp.toLp 2 (Y *ᵥ x)

theorem image_column (Y W : Mat n) (i : Fin n) :
    column (Y * W) i = image Y (W.col i) := rfl

/-- Triangular changes are chosen with respect to the symmetric pairing,
not the terminal Euclidean norm. Hadamard then applies to all position
columns at once, with both signs present. -/
theorem paired_volume (Y Z : Mat n) (side : Fin n → Bool) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (hcross : ∀ i j x y, side i ≠ side j → Tail side i x → Tail side j y →
      pairing (Yᵀ * Z) x y + pairing (Yᵀ * Z) y x = 0)
    (hbound : ∀ i x, Tail side i x → 0 < ‖image Y x‖ ∧
      ‖image Y x‖ * r i ≤ pairing (Yᵀ * Z) x x) :
    (∏ i, r i) ≤ |Z.det| := by
  let M := Yᵀ * Z
  have hpos (i x) (h : Tail side i x) : 0 < pairing M x x := by
    obtain ⟨hp, he⟩ := hbound i x h
    exact (mul_pos hp (hr i)).trans_le he
  obtain ⟨W, hw, htail, hoff⟩ := eliminate (rescale hpos) hcross
  let q := fun i => pairing M (W.col i) (W.col i)
  let N := Wᵀ * M * W
  have hN : N + Nᵀ = diagonal q + diagonal q := by
    ext i j
    change (Wᵀ * M * W) i j + (Wᵀ * M * W) j i =
      Matrix.diagonal q i j + Matrix.diagonal q i j
    rw [congruence, congruence]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    rw [diagonal_apply_ne _ hij, add_zero]
    exact hoff i j hij
  have hq : ∀ i, 0 < q i := fun i => hpos _ _ (htail i)
  have hp (i) : 0 < ‖column (Y * W) i‖ := (hbound i _ (htail i)).1
  apply le_of_mul_le_mul_left _ (Finset.prod_pos (s := Finset.univ) (fun i _ => hp i))
  calc
    (∏ i, ‖column (Y*W) i‖) * ∏ i, r i = ∏ i, ‖column (Y*W) i‖ * r i :=
      Finset.prod_mul_distrib.symm
    _ ≤ ∏ i, q i := Finset.prod_le_prod₀ (fun i _ => (mul_pos (hp i) (hr i)).le)
      (fun i _ => (hbound i _ (htail i)).2)
    _ ≤ |N.det| := diagonal_lower hN hq
    _ = |(Y * W).det| * |Z.det| := by simp [N, M, det_mul, det_transpose, hw, abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hadamard _) (abs_nonneg _)

/-- Change the signs of the position columns on the side for which
time was reversed. The mixed symmetric part then vanishes. -/
def sign (s : Bool) : ℝ := if s then -1 else 1

def signed (B : Mat n) (side : Fin n → Bool) := B * diagonal (fun i => sign (side i))

theorem signed_pairing (B C : Mat n) (side : Fin n → Bool) (s : Bool)
    {x : Coeff n} (hx : supported side s x) (y : Coeff n) :
    pairing ((signed B side)ᵀ * C) x y = sign s * pairing (Bᵀ * C) x y := by
  let R := diagonal (fun i => sign (side i))
  have hx' : x ᵥ* R = sign s • x := by
    funext i
    rw [show R = diagonal (fun i => sign (side i)) from rfl, vecMul_diagonal,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi : side i = s
    · rw [hi, mul_comm]
    simp [hx i hi]
  unfold pairing signed
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
    hx', smul_dotProduct, smul_eq_mul]

theorem cross_cancel (B C : Mat n) (hsym : (Bᵀ * C)ᵀ = Bᵀ * C)
    (side : Fin n → Bool) (i j : Fin n) (x y : Coeff n) (hn : side i ≠ side j)
    (hx : Tail side i x) (hy : Tail side j y) :
    pairing ((signed B side)ᵀ * C) x y + pairing ((signed B side)ᵀ * C) y x = 0 := by
  rw [signed_pairing B C side _ hx.2.1, signed_pairing B C side _ hy.2.1]
  have he : pairing (Bᵀ * C) x y = pairing (Bᵀ * C) y x := by
    unfold pairing
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hsign : sign (side i) = -sign (side j) := by
    cases hi : side i <;> cases hj : side j <;> simp_all [sign]
  rw [he, hsign]
  ring

end Energy

end MarkedFibres
