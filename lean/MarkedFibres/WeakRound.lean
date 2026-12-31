-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Weak comparison with a fixed curvature tensor

The compact space represents the weakly closed unit ball of the joint
energy and the compact set of admissible curvature tensors. The residual
is the squared dual norm. We isolate exactly what has to be shown for the
geometric realization of this compact space.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

namespace Round

variable {Z : Type} [TopologicalSpace Z]

theorem scaled_lsc {f : Z → ℝ} (hf : LowerSemicontinuous f) {c : ℝ} (hc : 0 ≤ c) :
    LowerSemicontinuous (fun x => c * f x) := by
  rcases hc.eq_or_lt with h | h
  · subst c
    simpa using (continuous_const (y := (0 : ℝ)) (X := Z)).lowerSemicontinuous
  intro x b hb
  have hl : b/c < f x := (div_lt_iff₀ h).mpr (by simpa [mul_comm] using hb)
  filter_upwards [hf x _ hl] with y hy
  exact (by simpa [mul_comm] using (div_lt_iff₀ h).mp hy : b < c * f y)

/-- A continuous mixed term against a lower semicontinuous quadratic
cost. Where the residual vanishes, the comparison comes from the
fixed-tensor identity and the curvature bound on L. -/
structure Sphere (Z : Type) [TopologicalSpace Z] (κ : ℝ) where
  mixed : Z → ℝ
  cost : Z → ℝ
  squareL : Z → ℝ
  residual : Z → ℝ
  pairing : Continuous mixed
  weak_cost : LowerSemicontinuous cost
  weak_residual : LowerSemicontinuous residual
  nonneg : ∀ x, 0 ≤ residual x
  curvature : ∀ x, cost x ≤ κ * squareL x
  fixed_tensor : ∀ x, residual x = 0 → mixed x ≤ cost x - squareL x

def factor (κ : ℝ) : ℝ := 1 - 1 / κ

variable {κ : ℝ}
theorem factor_bounds (hk : 1 ≤ κ) : 0 ≤ factor κ ∧ factor κ < 1 := by
  have hp : 0 < κ := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)), sub_lt_self _ (by positivity)⟩

namespace Sphere
variable (F : Sphere Z κ)

theorem central (hk : 1 ≤ κ) (x : Z) (hx : F.residual x = 0) :
    F.mixed x ≤ factor κ * F.cost x := by
  have hp : 0 < κ := by linarith
  have hb : F.cost x / κ ≤ F.squareL x := (div_le_iff₀ hp).mpr
    (by simpa [mul_comm] using F.curvature x)
  rw [factor, sub_mul, one_mul, one_div, inv_mul_eq_div]
  exact (F.fixed_tensor x hx).trans (sub_le_sub_left hb _)

/-- The worst positive violation on the unit ball stays a positive
distance from the zero-residual locus. This proves the penalty estimate
without choosing a sequence of extremizers. -/
theorem penalty [CompactSpace Z] (hk : 1 ≤ κ) {γ : ℝ} (hg : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, F.mixed x ≤ factor κ * F.cost x + γ + C * F.residual x := by
  let gap := fun x => factor κ * F.cost x + -F.mixed x
  have hgap : LowerSemicontinuous gap :=
    (scaled_lsc F.weak_cost (factor_bounds hk).1).add F.pairing.neg.lowerSemicontinuous
  let bad := gap ⁻¹' Iic (-γ)
  have hbad : IsCompact bad := (hgap.isClosed_preimage _).isCompact
  by_cases hne : bad.Nonempty
  · obtain ⟨x, hx, hxMin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hbad
      (F.weak_residual.lowerSemicontinuousOn _)
    obtain ⟨y, hy, hyMin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hbad
      (hgap.lowerSemicontinuousOn _)
    have hp : 0 < F.residual x := by
      apply lt_of_le_of_ne (F.nonneg x)
      intro he
      have hbx : factor κ * F.cost x + -F.mixed x ≤ -γ := hx
      linarith [F.central hk x he.symm]
    have hby : gap y ≤ -γ := hy
    let C := -gap y / F.residual x
    have hc : 0 ≤ C := div_nonneg (by linarith) hp.le
    refine ⟨C, hc, fun z => ?_⟩
    by_cases hz : z ∈ bad
    · have hm := mul_le_mul_of_nonneg_left (hxMin hz) hc
      have he : C * F.residual x = -gap y := div_mul_cancel₀ _ hp.ne'
      have hm' : gap y ≤ factor κ * F.cost z + -F.mixed z := hyMin hz
      linarith only [hm, he, hm', hg]
    · have hgz : ¬ factor κ * F.cost z + -F.mixed z ≤ -γ := hz
      linarith [mul_nonneg hc (F.nonneg z)]
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have hsg : ¬ factor κ * F.cost x + -F.mixed x ≤ -γ := fun h => hne ⟨x, h⟩
    linarith

/-- Homogeneous data of arbitrary joint energy. The zero state is allowed. -/
def Scaled (mixed cost energy residual : ℝ) : Prop :=
  (mixed = 0 ∧ cost = 0 ∧ energy = 0 ∧ residual = 0) ∨
    (0 < energy ∧ ∃ x, mixed = energy * F.mixed x ∧ cost = energy * F.cost x ∧
      residual = energy * F.residual x)

theorem weak_round [CompactSpace Z] (hk : 1 ≤ κ) {γ : ℝ} (hg : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m k e r, F.Scaled m k e r →
      m ≤ factor κ * k + γ * e + C * r := by
  obtain ⟨C, hc, hb⟩ := F.penalty hk hg
  refine ⟨C, hc, ?_⟩
  rintro m k e r (⟨rfl, rfl, rfl, rfl⟩ | ⟨he, x, rfl, rfl, rfl⟩)
  · simp
  linarith only [mul_le_mul_of_nonneg_left (hb x) he.le]

end Sphere
end Round

end MarkedFibres
