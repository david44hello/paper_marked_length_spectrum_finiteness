-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Neighbourhood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a local bound along each line to a global Lipschitz bound -/
@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

theorem local_to_global {Y : Type} [MetricSpace Y] {f : P.X → Y} (hf : Continuous f) {K : ℝ}
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, dist (f x) (f y) ≤ K * dist x y) (x y : P.X) :
    dist (f x) (f y) ≤ K * dist x y := by
  obtain ⟨v, t, hv, ht⟩ := P.join x y
  let ray := fun s => P.foot (A.flow s v)
  have hi : Isometry ray := isometry_iff_dist_eq.mpr fun s u => by
    rw [Real.dist_eq]
    exact P.line _ _ _
  let c := fun s : ℝ => ray (s*t)
  have hc : Continuous c := hi.continuous.comp (continuous_id.mul continuous_const)
  have hz : c 0 = x := by simp only [c, ray, zero_mul, A.zero, hv]
  have ho : c 1 = y := by simp only [c, ray, one_mul, ht]
  have hxy : dist x y = |t| := by
    rw [← hz, ← ho, show c 0 = ray 0 by simp [c], show c 1 = ray t by simp [c],
      hi.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  let U := {s : ℝ | dist (f x) (f (c s)) ≤ K * (s * |t|)}
  have hclosed : IsClosed U := isClosed_le (continuous_const.dist (hf.comp hc))
    (continuous_const.mul (continuous_id.mul continuous_const))
  have hzero : (0 : ℝ) ∈ U := by simp [U, hz]
  have cover : Set.Icc (0:ℝ) 1 ⊆ U := by
    apply (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hzero
    rintro s ⟨hs,_⟩
    have hh := (hc.continuousAt (x := s)).continuousWithinAt (s := Set.Ioi s)
    filter_upwards [hh (hl (c s)), self_mem_nhdsWithin] with u hu hsu
    have hu' : dist (f (c s)) (f (c u)) ≤ K * dist (c s) (c u) := hu
    have he : dist (c s) (c u) = (u-s)*|t| := by
      rw [show c s = ray (s*t) by rfl, show c u = ray (u*t) by rfl, hi.dist_eq,
        Real.dist_eq, abs_sub_comm, ← sub_mul, abs_mul,
        abs_of_pos (sub_pos.mpr (show s < u from hsu))]
    rw [he] at hu'
    change dist (f x) (f (c s)) ≤ K * (s * |t|) at hs
    change dist (f x) (f (c u)) ≤ K * (u * |t|)
    linarith only [dist_triangle (f x) (f (c s)) (f (c u)), hu', hs]
  have hend : dist (f x) (f (c 1)) ≤ K * (1 * |t|) := cover ⟨zero_le_one, le_rfl⟩
  rwa [ho, one_mul, ← hxy] at hend

end Cover
end MarkedFibres
