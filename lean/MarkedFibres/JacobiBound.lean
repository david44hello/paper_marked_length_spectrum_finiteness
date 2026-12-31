-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.FrameVolume
public import MarkedFibres.FocalCosts
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Pointwise determinant comparison, including repeated crossings -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open Matrix
open scoped Matrix RealInnerProductSpace
namespace Energy
namespace Family
variable {n : ℕ} {α : ℝ} (F : Family (Vec n) n α)

theorem frame_continuous : Continuous (frame F.V) := by
  apply continuous_matrix
  intro i j
  have hv : Continuous (F.V j) := continuous_iff_continuousAt.mpr fun t => (F.dV j t).continuousAt
  change Continuous fun t => F.V j t i
  fun_prop

/-- The velocity columns dominate the product of their initial lengths
and all the curvature comparison factors. -/
theorem volume (ha : 0 < α) (ho : F.Orthogonal)
    (hn : ∀ i, 0 < ‖F.V i (F.time i)‖) (t : ℝ) :
    (∏ i, F.factor t i) ≤ |(frame F.V t).det| := by
  have hc : Continuous (fun u => ∏ i, F.factor u i) := by
    apply continuous_finsetProd
    intro i _
    unfold factor
    fun_prop
  have hd := (Set.finite_range F.time).countable.dense_compl ℝ
  have hh (u : ℝ) (hu : u ∈ (Set.range F.time)ᶜ) :
      (∏ i, F.factor u i) ≤ |(frame F.V u).det| :=
    F.away ha ho hn (fun i he => hu ⟨i, he⟩)
  exact le_on_closure hh hc.continuousOn F.frame_continuous.matrix_det.abs.continuousOn (hd t)

/-- If the columns are the images through C of the focal bases W,
the estimate itself proves W is nonsingular. -/
theorem independent (ha : 0 < α) (ho : F.Orthogonal)
    (hn : ∀ i, 0 < ‖F.V i (F.time i)‖) {W C : Mat n} {t : ℝ}
    (hw : frame F.V t = C * W) : W.det ≠ 0 := by
  have hp : 0 < ∏ i, F.factor t i :=
    Finset.prod_pos fun i _ => mul_pos (hn i) (cosh_pos _)
  have hh := hp.trans_le (F.volume ha ho hn t)
  intro hz
  rw [hw, det_mul, hz, mul_zero, abs_zero] at hh
  exact (lt_irrefl _ hh)

/-- The crossing speed identity for the polarization on one block.
Here the list of d columns is orthonormal within each kernel, without
any orthogonality requirement across different kernels. -/
def Speeds (D : Fin n → ℝ) : Prop :=
  ∀ i j, F.time i = F.time j →
    ⟪F.V i (F.time i), F.V j (F.time j)⟫ = if i = j then (D i)⁻¹ else 0

theorem speed_length {D : Fin n → ℝ} (hs : F.Speeds D) (i : Fin n) :
    ‖F.V i (F.time i)‖ = (√(D i))⁻¹ := by
  have he := hs i i rfl
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at he
  rw [← Real.sqrt_inv, ← he, Real.sqrt_sq (norm_nonneg _)]

theorem pointwise_bound (ha : 0 < α) {D : Fin n → ℝ} (hD : ∀ i, 0 < D i)
    (hs : F.Speeds D) {W : Mat n} (hu : ∀ i, ‖column W i‖ = 1)
    (C : ℝ → Mat n) (hw : ∀ t, frame F.V t = C t * W) :
    W.det ≠ 0 ∧ ∀ t, Focal.bound D F.time α t ≤ |(C t).det| := by
  have ho : F.Orthogonal := fun i j hne he => (hs i j he).trans (ite_eq_right hne)
  have hn (i) : 0 < ‖F.V i (F.time i)‖ := by
    rw [F.speed_length hs]
    exact inv_pos.mpr (sqrt_pos.mpr (hD i))
  refine ⟨F.independent ha ho hn (hw 0), fun t => ?_⟩
  have hs' := F.volume ha ho hn t
  rw [hw, det_mul, abs_mul] at hs'
  have hle : |W.det| ≤ 1 := by simpa only [hu, Finset.prod_const_one] using hadamard W
  have he : Focal.bound D F.time α t = ∏ i, F.factor t i := by
    unfold Focal.bound factor
    simp_rw [F.speed_length hs]
  rw [he]
  exact hs'.trans (mul_le_of_le_one_right (abs_nonneg _) hle)

end Family
end Energy

end MarkedFibres
