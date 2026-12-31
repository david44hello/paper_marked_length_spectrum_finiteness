-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Cluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The partial derivatives at a multiple crossing

Only the undifferentiated symplectic pairing of transported Jacobi
data is used. The initial position of a varied field is recovered
by differentiating its vanishing on the diagonal.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace
namespace Energy
namespace Family
open Inertia
variable {n : ℕ} {α : ℝ}

/-- Vary the initial vertical space at time s and evaluate at absolute
time t. The columns are expressed in the same fixed parallel frames. -/
structure Moving (F : Family (Vec n) n α) (W : Mat n) (D : Fin n → ℝ) where
  root : Fin n → ℝ → ℝ
  roots : ∀ i, root i 0 = F.time i
  ordered : ∀ t, Monotone (fun i => root i t)
  deriv : ∀ i, HasDerivAt (root i) (D i) 0
  source : Fin n → ℝ × ℝ → Vec n
  dsource : Fin n → ℝ × ℝ →L[ℝ] Vec n
  source_diff : ∀ i, HasFDerivAt (source i) (dsource i) (0,0)
  start : ∀ i s, source i (s,s) = 0
  velocity : ∀ i, dsource i (0,1) = column W i
  X : Fin n → ℝ × ℝ → Vec n
  C : ℝ × ℝ → Vec n →ₗ[ℝ] Vec n
  value : ∀ i t, X i (0,t) = F.J i t
  rate : ∀ i t, C (0,t) (column W i) = F.V i t
  diff_X : ∀ i t, DifferentiableAt ℝ (X i) (0,t)
  diff_C : ∀ i t, DifferentiableAt ℝ (fun p => C p (column W i)) (0,t)
  wronskian : ∀ i j s t,
    ⟪X i (s,t), F.V j t⟫ - ⟪C (s,t) (column W i), F.J j t⟫ =
      ⟪source i (s,0), column W j⟫
  Q : ℝ × ℝ → Form (Vec n)
  pairing : ∀ p i v, Q p (column W i) v = ⟪X i p, C p v⟫
  first : ∀ i, ∃ k, F.time k = F.time i ∧
    Nonempty (First (fun s => Q (s,root k s)))

namespace Moving
variable {F : Family (Vec n) n α} {W : Mat n} {D : Fin n → ℝ} (A : Moving F W D)

theorem moving_start (i : Fin n) : A.dsource i (1,0) = -column W i := by
  have ht := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))
  have hz : HasDerivAt (fun s => A.source i (s,s)) (A.dsource i (1,1)) 0 :=
    (A.source_diff i).comp_hasDerivAt (f := fun s : ℝ => (s,s)) 0 ht
  have he := hz.unique (show HasDerivAt (fun s => A.source i (s,s)) 0 0 by
    simp_rw [A.start]; exact hasDerivAt_const _ _)
  rw [show ((1,1):ℝ × ℝ) = (1,0)+(0,1) by ext <;> simp, map_add, A.velocity] at he
  exact eq_neg_of_add_eq_zero_left he

theorem source_partial (i j : Fin n) :
    ⟪fderiv ℝ (A.X i) (0,F.time j) (1,0), F.V j (F.time j)⟫ =
      -⟪column W i,column W j⟫ := by
  let u := F.time j
  have hx : HasDerivAt (fun s => A.X i (s,u)) (fderiv ℝ (A.X i) (0,u) (1,0)) 0 :=
    (A.diff_X i u).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ u))
  have hs : HasDerivAt (fun s => A.source i (s,0)) (A.dsource i (1,0)) 0 :=
    (A.source_diff i).comp_hasDerivAt (f := fun s : ℝ => (s,(0:ℝ))) 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ)))
  have he : (fun s => ⟪A.X i (s,u), F.V j u⟫) =
      (fun s => ⟪A.source i (s,0), column W j⟫) := by
    funext s
    simpa only [u, F.vanish, inner_zero_right, sub_zero] using A.wronskian i j s (F.time j)
  have h1 := HasDerivAt.inner ℝ hx (hasDerivAt_const _ (F.V j u))
  have h2 := HasDerivAt.inner ℝ hs (hasDerivAt_const _ (column W j))
  rw [he] at h1
  simpa only [inner_zero_right, zero_add, A.moving_start, inner_neg_left] using h1.unique h2

theorem time_partial (i : Fin n) (t : ℝ) :
    fderiv ℝ (A.X i) (0,t) (0,1) = F.V i t := by
  have hx : HasDerivAt (fun u => A.X i (0,u)) (fderiv ℝ (A.X i) (0,t) (0,1)) t :=
    (A.diff_X i t).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' t))
  simp_rw [A.value] at hx
  exact hx.unique (F.dJ i t)

def variation : F.Variation W D where
  root := A.root
  Q := A.Q
  roots := A.roots
  ordered := A.ordered
  deriv := A.deriv
  first := A.first
  kernel i z := by rw [A.pairing, A.value, F.vanish, inner_zero_left]
  partials i j h := by
    have hd := HasFDerivAt.inner ℝ (A.diff_X i (F.time i)).hasFDerivAt
      (A.diff_C j (F.time i)).hasFDerivAt
    simp_rw [A.pairing]
    refine ⟨_, hd, ?_, ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, A.value, F.vanish, inner_zero_left, zero_add, A.rate]
      rw [h, A.source_partial]
    · simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, A.value, F.vanish, inner_zero_left, zero_add, A.rate,
        A.time_partial]
      rw [h]

include A in
theorem determinant (ha : 0 < α) (hD : ∀ i, 0 < D i)
    (hw : ∀ i j, F.time i = F.time j →
      ⟪column W i,column W j⟫ = if i = j then 1 else 0)
    (C : ℝ → Mat n) (hc : ∀ t, frame F.V t = C t * W) :
    W.det ≠ 0 ∧ ∀ t, Focal.bound D F.time α t ≤ |(C t).det| := by
  have hup (i : Fin n) : ‖column W i‖ = 1 := by
    have hi := hw i i rfl
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (column W i)]
  exact F.pointwise_bound ha hD (A.variation.speeds hD hw) hup C hc

end Moving
end Family
end Energy

end MarkedFibres
