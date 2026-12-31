-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Columns
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-sided Jacobi volume estimate away from crossings -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open Matrix
open scoped Matrix RealInnerProductSpace
namespace Energy
variable {n : ℕ} {α t : ℝ}

/-- A matrix specified by its Euclidean columns. -/
def frame (G : Fin n → ℝ → Vec n) (t : ℝ) : Mat n :=
  Matrix.of fun i j => G j t i

theorem frame_image (G : Fin n → ℝ → Vec n) (t : ℝ) (x : Coeff n) :
    image (frame G t) x = Family.combine G t x := by
  apply WithLp.ofLp_injective
  rw [Family.combine, WithLp.ofLp_sum]
  funext i
  rw [Finset.sum_apply]
  change ((frame G t) *ᵥ x) i = _
  rw [mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (G j t i) * x j = x j * (G j t i)
  exact mul_comm _ _

theorem pairing_eq_inner (B C : Mat n) (x y : Coeff n) :
    pairing (Bᵀ * C) x y = ⟪image B x, image C y⟫ := by
  rw [pairing, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, image, image,
    EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

theorem signed_norm (B : Mat n) (side : Fin n → Bool) (s : Bool)
    {x : Coeff n} (hx : supported side s x) :
    ‖image (signed B side) x‖ = ‖image B x‖ := by
  have he : diagonal (fun j => sign (side j)) *ᵥ x = sign s • x := by
    funext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : side i = s
    · rw [hi]
    simp [hx i hi]
  unfold signed image
  rw [← mulVec_mulVec, he, mulVec_smul]
  cases s <;> simp [sign]

namespace Family
variable (F : Family (Vec n) n α)

theorem frame_symmetry (t : ℝ) : ((frame F.J t)ᵀ * frame F.V t)ᵀ = (frame F.J t)ᵀ * frame F.V t := by
  have he (i j : Fin n) :
      ((frame F.J t)ᵀ * frame F.V t) i j = ⟪F.J i t, F.V j t⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  ext i j
  rw [transpose_apply, he, he, F.symmetric]

def factor (t : ℝ) (i : Fin n) := ‖F.V i (F.time i)‖ * cosh (α*(t-F.time i))

def future (t : ℝ) (i : Fin n) := decide (t < F.time i)

theorem side_bound (ha : 0 < α) (ho : F.Orthogonal)
    (hn : ∀ i, 0 < ‖F.V i (F.time i)‖) (ht : ∀ i, F.time i ≠ t)
    (hs : Antitone (fun j => |t-F.time j|)) (i : Fin n) (x : Coeff n)
    (hx : Tail (F.future t) i x) :
    0 < ‖image (signed (frame F.J t) (F.future t)) x‖ ∧
    ‖image (signed (frame F.J t) (F.future t)) x‖ * F.factor t i ≤
      pairing ((signed (frame F.J t) (F.future t))ᵀ * frame F.V t) x x := by
  rw [signed_norm _ _ _ hx.2.1, signed_pairing _ _ _ _ hx.2.1,
    pairing_eq_inner, frame_image, frame_image]
  have hrel (j) (hj : x j ≠ 0) : |t-F.time j| ≤ |t-F.time i| :=
    hs (le_of_not_gt (fun h => hj (hx.2.2 j h)))
  have hsame (j) (hj : x j ≠ 0) : F.future t j = F.future t i :=
    Classical.byContradiction (fun h => hj (hx.2.1 j h))
  rcases lt_or_gt_of_ne (ht i) with h | h
  · have he : F.future t i = false := by simp [future, not_lt.mpr h.le]
    rw [he, show sign false = 1 from rfl, one_mul]
    refine F.final_bound ⟨hx.1,h,?_⟩ ha ho (hn i)
    intro j hj
    have hs' := (hsame j hj).trans he
    simp only [future, decide_eq_false_iff_not, not_lt] at hs'
    have hm := hrel j hj
    rw [abs_of_nonneg (sub_nonneg.mpr hs'), abs_of_pos (sub_pos.mpr h)] at hm
    exact ⟨by linarith, lt_of_le_of_ne hs' (ht j)⟩
  · have he : F.future t i = true := by simp [future, h]
    rw [he, show sign true = -1 from rfl, neg_one_mul]
    refine F.back_bound ⟨hx.1,neg_lt_neg h,?_⟩ ha ho (hn i)
    intro j hj
    have hs' := (hsame j hj).trans he
    simp only [future, decide_eq_true_eq] at hs'
    have hm := hrel j hj
    rw [abs_of_neg (sub_neg.mpr hs'), abs_of_neg (sub_neg.mpr h)] at hm
    change -F.time i ≤ -F.time j ∧ -F.time j < -t
    exact ⟨by linarith, neg_lt_neg hs'⟩

theorem sorted_bound (ha : 0 < α) (ho : F.Orthogonal)
    (hn : ∀ i, 0 < ‖F.V i (F.time i)‖) (ht : ∀ i, F.time i ≠ t)
    (hs : Antitone (fun j => |t-F.time j|)) :
    (∏ i, F.factor t i) ≤ |(frame F.V t).det| :=
  paired_volume _ _ (F.future t) _ (fun i => mul_pos (hn i) (cosh_pos _))
    (cross_cancel _ _ (F.frame_symmetry t) _) (F.side_bound ha ho hn ht hs)

def permute (e : Equiv.Perm (Fin n)) : Family (Vec n) n α where
  time i := F.time (e i)
  J i := F.J (e i)
  V i := F.V (e i)
  K := F.K
  dJ i := F.dJ (e i)
  dV i := F.dV (e i)
  curvature := F.curvature
  symmetric i j := F.symmetric (e i) (e j)
  vanish i := F.vanish (e i)

theorem away (ha : 0 < α) (ho : F.Orthogonal)
    (hn : ∀ i, 0 < ‖F.V i (F.time i)‖) (ht : ∀ i, F.time i ≠ t) :
    (∏ i, F.factor t i) ≤ |(frame F.V t).det| := by
  let e := Tuple.sortDesc (fun j => |t-F.time j|)
  have h := (F.permute e).sorted_bound (t := t) ha
    (fun i j hne he => ho _ _ (e.injective.ne hne) he) (fun i => hn (e i)) (fun i => ht (e i))
    (Tuple.antitone_sortDesc (fun j => |t-F.time j|))
  change (∏ i, F.factor t (e i)) ≤ |((frame F.V t).submatrix (Equiv.refl _) e).det| at h
  rwa [Equiv.prod_comp e (F.factor t), Matrix.abs_det_submatrix_equiv_equiv] at h

end Family
end Energy

end MarkedFibres
