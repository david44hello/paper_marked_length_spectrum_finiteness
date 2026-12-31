-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ManifoldResults
public import MarkedFibres.Speed
public import MarkedFibres.StretchGap
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mean speed gap on actual marked manifolds (Main Theorem `main:speed` and Theorem `variablestretch`)

Wires `MarkedFibres.Cover.mean_speed_gap`, `MarkedFibres.Stretch.Tests.variable_stretch`,
and `MarkedFibres.Marked.FamilyData` directly to smooth closed connected negatively curved
Riemannian manifolds `Marked Γ d`, handling a diameter bound on EITHER `M` or `N`
with no lower curvature bound on `M`.
-/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory ContactRigidity

namespace MarkedFibres.Marked

variable {Γ : Type} [Group Γ] {d : ℕ}

/-- Any marked realization of diameter at most `D` satisfies `Cover.OrbitBound D`. -/
theorem orbitBound_of_diameter {ℓ : Γ → ℝ} (F : FamilyData d ℓ) (hd : 1 ≤ d)
    (W P : Family d ℓ) {D : ℝ} (hD : P.val.diameter ≤ D) :
    (F.view hd W P).OrbitBound D :=
  fun x => F.reps hd W P x hD

/-- Explicit lower bound `1 ≤ arcosh 2`. -/
theorem one_le_arcosh_two : (1 : ℝ) ≤ Real.arcosh 2 := by
  have hcosh1 : Real.cosh 1 ≤ Real.cosh (Real.arcosh 2) := by
    rw [Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2), Real.cosh_eq]
    have he3 : Real.exp 1 ≤ 3 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
    have hei : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_neg]
      exact inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have hnn : 0 ≤ Real.arcosh 2 := Real.arcosh_nonneg (by norm_num)
  have habs := Real.cosh_le_cosh.mp hcosh1
  rwa [abs_of_nonneg zero_le_one, abs_of_nonneg hnn] at habs

/-- Part 1 of Main Theorem `main:speed` / Theorem `variablestretch` on actual marked manifolds:
given any `T : Stretch.Tests μ p c_ang γ K` with `c_ang > 0` (whose `angular`, `gradient`,
`constant_test`, and `radius_test` fields are assumed), the mean speed satisfies
`1 ≤ ∫ x, T.E x ∂μ` without any diameter bound, non-isometry assumption, `FamilyData.Small`,
`Cover.Rebase`, or `Cover.BallData`. -/
theorem main_speed_lower {p c_ang γ K : ℝ} (hc : 0 < c_ang)
    {ℓ : Γ → ℝ} (P : Family d ℓ)
    [MeasurableSpace P.val.M] {μ : Measure P.val.M} [IsProbabilityMeasure μ]
    (T : Stretch.Tests μ p c_ang γ K) :
    1 ≤ ∫ x, T.E x ∂μ :=
  T.mean_speed hc.le

/-- Main Theorem `main:speed` / Theorem `variablestretch` on actual marked manifolds:
given `d ≥ 3`, positive parameters `δ, L, U, c_ang`, `p ≥ 1`, `γ < 1`, `K ≥ 0`,
`F : FamilyData d ℓ` (supplying `Lines`, `Alignment`, `LiftsDistances`), `Q.Pinched κ`,
`F.Bounds` (at `arcosh 2`), `F.Small` (Theorem `unif` at `δ`), `Cover.Rebase`, a probability
measure `μ` on `P.M`, lifts `z, o`, `T : Stretch.Tests μ p c_ang γ K` (whose `angular`,
`gradient`, `constant_test`, and `radius_test` fields are steps of this paper's own proof
assumed here), integrability of `radius ∘ z`, identification `T.a = min 1 (radiusAt z o)`
a.e., `B : Cover.BallData` at radius `D + 2 * arcosh 2` and scale `δ` (including `lower`,
`unfold_radius`, `unfold_constant`, and the source-cover volume bound `upper`, which is a
step of Section 21 assumed here), a diameter bound `P.diameter ≤ D ∨ Q.diameter ≤ D`, and
non-isometry `¬ P.Equivalent Q`, we deduce `1 ≤ ∫ T.E dμ`, `0 < speedGap`, and
`1 + speedGap ≤ ∫ T.E dμ` with no lower curvature bound on `P`.
(See `main_speed_lower` for Part 1 `1 ≤ ∫ T.E dμ` without `hdiam`, `hnoniso`, or the gap
hypotheses.) -/
theorem main_speed_gap {κ δ D p c_ang γ K L U : ℝ} (hd : 3 ≤ d)
    (hδ : 0 < δ) (hl : 0 < L) (hu : 0 < U)
    (hp : 1 ≤ p) (hc : 0 < c_ang) (hg : γ < 1) (hk : 0 ≤ K)
    {ℓ : Γ → ℝ} (F : FamilyData d ℓ) (P Q : Family d ℓ)
    (hq : Q.val.Pinched κ)
    (hcmp : F.Bounds (by omega) κ (Real.arcosh 2))
    (hsmall : F.Small (by omega) κ δ)
    (hreb : (F.view (by omega) P P).Rebase (F.view (by omega) P Q))
    [MeasurableSpace P.val.M] {μ : Measure P.val.M} [IsProbabilityMeasure μ]
    (z : P.val.M → P.val.Lift) (o : P.val.M → Q.val.Lift)
    (T : Stretch.Tests μ p c_ang γ K)
    (hi : Integrable (fun x => (F.view (by omega) P P).radius (F.view (by omega) P Q) (z x)) μ)
    (he : ∀ᵐ x ∂μ, T.a x = min 1 ((F.view (by omega) P P).radiusAt (F.view (by omega) P Q) (z x) (o x)))
    (B : (F.view (by omega) P P).BallData (F.view (by omega) P Q) μ z (D + 2 * Real.arcosh 2) δ L U)
    (hdiam : P.val.diameter ≤ D ∨ Q.val.diameter ≤ D)
    (hnoniso : ¬ P.val.Equivalent Q.val) :
    1 ≤ (∫ x, T.E x ∂μ) ∧
    0 < Cover.speedGap p c_ang γ K δ L U (Real.arcosh 2) ∧
    1 + Cover.speedGap p c_ang γ K δ L U (Real.arcosh 2) ≤ ∫ x, T.E x ∂μ := by
  have hd1 : 1 ≤ d := by omega
  have hH1 : (1 : ℝ) ≤ Real.arcosh 2 := one_le_arcosh_two
  have ho : (F.view hd1 P P).OrbitBound D ∨ (F.view hd1 P Q).OrbitBound D :=
    hdiam.imp (orbitBound_of_diameter F hd1 P P) (orbitBound_of_diameter F hd1 P Q)
  have hnotm : ¬ (F.view hd1 P P).MarkedIsometric (F.view hd1 P Q) := fun hm =>
    hnoniso hm
  have hgap := Cover.mean_speed_gap (hcmp P P Q hq) hreb hδ hl hu hH1 hp hc hg hk z o T hi he B ho
    (hsmall P P Q hq) hnotm
  exact ⟨T.mean_speed hc.le, Cover.speedGap_pos p hc hg hk hδ hl hu hH1, hgap⟩

end MarkedFibres.Marked
