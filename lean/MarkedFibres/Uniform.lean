-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Exceptional
public import MarkedFibres.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A uniform threshold from the angular estimates

The constants and the compact family are fixed before the pair of
manifolds. The two radial integrals and the curvature transfer enter
separately. The estimates themselves require geometric proofs.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory

namespace Round
variable {Z : Type} [TopologicalSpace Z] {κ C ε D : ℝ} {F : Sphere Z κ}

theorem small_coefficient {a : ℝ} (ha : 0 < a) {L : ℝ} (hl : 0 ≤ L) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t*L < a := by
  let t := min 1 (a/(L+1))
  have ht : 0 < t := by unfold t; positivity
  have hm := (le_div_iff₀ (by positivity : 0 < L+1)).mp
    (show t ≤ a/(L+1) from min_le_right _ _)
  exact ⟨t, ht, min_le_left _ _, by linarith⟩

/-- The three stages of moving a curvature evaluation. These estimates
are obligations of the small-fibre argument, not background assumptions. -/
structure Transfer (C ε D mixed : ℝ) where
  raw : ℝ
  regular : ℝ
  radial : |D - raw| ≤ C * ε * D
  replacement : |raw - regular| ≤ C * ε * D
  signed_degree : |2 * regular - mixed| ≤ C * ε * D

theorem Transfer.target {m : ℝ} (T : Transfer C ε D m) : |2*D - m| ≤ 5*C*ε*D := by
  obtain ⟨a,b⟩ := abs_le.mp T.radial
  obtain ⟨c,d⟩ := abs_le.mp T.replacement
  obtain ⟨e,f⟩ := abs_le.mp T.signed_degree
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- No division by the angular deficit. The same smallness constant
works for different probability spaces, base manifolds and deficits. -/
theorem uniform_threshold [CompactSpace Z] (F : Sphere Z κ) (hk : 1 ≤ κ)
    (hc : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (ε D : ℝ),
      0 ≤ ε → ε ≤ η → 0 ≤ D → ∀ A : Averages μ F C ε D,
      Transfer C ε D (∫ y, A.mixed y ∂μ) → D = 0 := by
  have hθ := (factor_bounds hk).2
  obtain ⟨γ, hg, _, hgc⟩ := small_coefficient (show 0 < 1-factor κ by linarith) hc
  obtain ⟨B, hb, he⟩ := all_fibres F hk hc hg
  obtain ⟨η, ht, ht1, htC⟩ := small_coefficient (show 0 < 1-factor κ by linarith)
    (show 0 ≤ 2*B*C + 5*C by positivity)
  refine ⟨η, ht, ?_⟩
  intro Y _ μ ε D hε hη hd A T
  have hh := aggregate A hk hc hd hε (hη.trans ht1) hg hb he
  have hu := (abs_le.mp T.target).2
  have hlt : 2 * factor κ + γ*C + 2*B*C*ε + 5*C*ε < 2 := by
    linarith only [hgc, htC, mul_le_mul_of_nonneg_right hη
      (show 0 ≤ 2*B*C + 5*C by positivity)]
  by_contra hne
  linarith only [hh, hu, mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne hd (Ne.symm hne))]

/-- A package of geometric estimates on one pair. In particular
construction of the displacement, smoothing, and both changes of
curvature evaluation are still required when applying the theorem. -/
structure GeometricEstimates (F : Sphere Z κ) (C ε D : ℝ) where
  Base : Type
  [meas : MeasurableSpace Base]
  μ : Measure Base
  averages : Averages μ F C ε D
  transfer : Transfer C ε D (∫ y, averages.mixed y ∂μ)

/-- Concrete non-vacuous witness for `Round.Sphere Unit 2` with positive `mixed = 1`, `cost = 2`,
`squareL = 1`, `residual = 0` attaining the Wu–Peng factor `factor 2 * 2 = 1`, together with a
non-trivial `Round.FibreBounds` witness at positive energy `e = 1` and `Round.GeometricEstimates`. -/
def witnessSphere : Sphere Unit 2 where
  mixed := fun _ => 1
  cost := fun _ => 2
  squareL := fun _ => 1
  residual := fun _ => 0
  pairing := continuous_const
  weak_cost := continuous_const.lowerSemicontinuous
  weak_residual := continuous_const.lowerSemicontinuous
  nonneg := fun _ => le_rfl
  curvature := fun _ => by norm_num
  fixed_tensor := fun _ _ => by norm_num

theorem witness_fibreBounds_pos : FibreBounds witnessSphere 1 1 1 2 1 1 0 where
  cost := by norm_num
  energy := by norm_num
  defect := by norm_num
  smoothing := le_rfl
  normalized := ⟨0, Or.inr ⟨zero_lt_one, (), by simp [witnessSphere], by simp [witnessSphere],
    by simp [witnessSphere]⟩, by norm_num⟩
  size := by norm_num

def witnessGeometricEstimates : GeometricEstimates witnessSphere 1 1 0 where
  Base := Unit
  μ := Measure.dirac ()
  averages := {
    mixed := fun _ => 0
    cost := fun _ => 0
    energy := fun _ => 0
    defect := fun _ => 0
    smoothing := fun _ => 0
    integrable_m := integrable_const _
    integrable_k := integrable_const _
    integrable_e := integrable_const _
    integrable_b := integrable_const _
    integrable_u := integrable_const _
    fibres := Eventually.of_forall fun _ => {
      cost := le_rfl
      energy := le_rfl
      defect := le_rfl
      smoothing := le_rfl
      normalized := ⟨0, Or.inl ⟨rfl, rfl, rfl, rfl⟩, by norm_num⟩
      size := by norm_num
    }
    goodcost := by simp
    energy_bound := by simp
    raw_error := by simp
    smooth_error := by simp
  }
  transfer := {
    raw := 0
    regular := 0
    radial := by simp
    replacement := by simp
    signed_degree := by simp
  }

end Round

namespace Cover
open Round

/-- The uniform criterion reduced to explicit angular estimates and
the equality case of the determinant inequality, at the scale
ε/(10(d+1)) used in the proof. -/
theorem reduce_uniform {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {κ C : ℝ}
    (d : ℕ) (F : Sphere Z κ) (hk : 1 ≤ κ) (hc : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S}
      (P Q : Cover A) (D : ℝ), 0 ≤ D → (D = 0 → P.Descends Q) →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → P.Fibres Q (ε/(10*(d+1 : ℝ))) →
        GeometricEstimates F C ε D) →
      P.Criterion Q δ := by
  obtain ⟨η, ht, hzero⟩ := uniform_threshold F hk hc
  let ε := min η 1
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε/(10*(d+1 : ℝ)), by positivity, ?_⟩
  intro Γ S _ A P Q D hD hE h hp
  let E := h ε he (min_le_right _ _) hp
  let m := E.meas
  exact hE (hzero E.μ ε D he.le (min_le_left _ _) hD E.averages E.transfer)

end Cover

end MarkedFibres
