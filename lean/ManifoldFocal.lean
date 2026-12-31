-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ManifoldResults
public import MarkedFibres.LocalSpread
public import MarkedFibres.DeterminantTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Focal-time determinant gap on actual marked manifolds (Main Theorem `main:focal`)

Wires `MarkedFibres.Focal.Data.determinant`, `MarkedFibres.LocalSpread.main_focal_from_local_spread`,
and `MarkedFibres.Marked.FamilyData` directly to smooth closed connected Riemannian manifolds
with both sectional curvatures in `[-κ, -1]` and a diameter bound on EITHER `M` or `N`.
-/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory ContactRigidity

namespace MarkedFibres.Marked

variable {Γ : Type} [Group Γ] {d : ℕ}

/-- Main Theorem `main:focal` on actual marked manifolds:
given `d ≥ 3`, `k ≥ 1`, positive `δ, b, U`, `F : FamilyData d ℓ` (supplying `Lines`, `Alignment`,
`LiftsDistances`), `P, Q` pinched in `[-k^2, -1]`, `F.Bounds` (at `arcosh 2`), `F.Small`
(Theorem `unif` at `δ`), diameter bound `P.diameter ≤ D ∨ Q.diameter ≤ D`, non-isometry
`¬ P.Equivalent Q`, crossing data `A : Focal.CrossingData μ d 1` with a.e. monotone `A.τ`,
the paper's own first crossing-speed bound `hu : ∀ᵐ v ∂μ, A.D v 0 ≤ k` (Theorem `focalsingular`,
assumed here), integrability of `A.defect 0`, symmetric kernel `W` with product integrability and
volume upper bound `hv : ∀ v, ∫ W v w dμ ≤ U`, and the local spread lower bound `hlocal`
(Theorem `localspread`, assumed here; `A` is linked to `P` and `Q` only through `hlocal`),
we deduce `c ≤ ∫ log (A.m v) dμ` and `1 < exp c ≤ ∫ A.m v dμ` for `c = b / U / (9 * k) > 0`. -/
theorem main_focal_gap {k δ D b U : ℝ} (hd : 3 ≤ d)
    (hk : 1 ≤ k) (_hδ : 0 < δ) (hb : 0 < b) (hU : 0 < U)
    {ℓ : Γ → ℝ} (F : FamilyData d ℓ) (P Q : Family d ℓ)
    (_hp_pinch : P.val.Pinched (k ^ 2)) (hq_pinch : Q.val.Pinched (k ^ 2))
    (hcmp : F.Bounds (by omega) (k ^ 2) (Real.arcosh 2))
    (hsmall : F.Small (by omega) (k ^ 2) δ)
    (hdiam : P.val.diameter ≤ D ∨ Q.val.diameter ≤ D)
    (hnoniso : ¬ P.val.Equivalent Q.val)
    {V : Type} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    (A : Focal.CrossingData μ d 1)
    (hτ : ∀ᵐ v ∂μ, Monotone (A.τ v))
    (hu : ∀ᵐ v ∂μ, A.D v ⟨0, by omega⟩ ≤ k)
    (hint : Integrable (A.defect ⟨0, by omega⟩) μ)
    (W : V → V → ℝ) (hs : ∀ v w, W v w = W w v)
    (he : Integrable (Function.uncurry (fun v w => W v w * A.defect ⟨0, by omega⟩ w)) (μ.prod μ))
    (hlocal : (F.view (by omega) P P).DenseLarge (F.view (by omega) P Q) δ (D + 2 * Real.arcosh 2) →
      ∀ v, b ≤ ∫ w, W v w * A.defect ⟨0, by omega⟩ w ∂μ)
    (hv : ∀ v, (∫ w, W v w ∂μ) ≤ U) :
    let c := b / U / (9 * k)
    0 < c ∧ c ≤ (∫ v, Real.log (A.m v) ∂μ) ∧
      1 < Real.exp c ∧ Real.exp c ≤ ∫ v, A.m v ∂μ := by
  have hd1 : 1 ≤ d := by omega
  have hH0 : 0 ≤ Real.arcosh 2 := Real.arcosh_nonneg (by norm_num)
  have ho : (F.view hd1 P P).OrbitBound D ∨ (F.view hd1 P Q).OrbitBound D :=
    hdiam.imp (fun h x => F.reps hd1 P P x h) (fun h x => F.reps hd1 P Q x h)
  have hdense := Cover.dense_either hH0 (hcmp P P Q hq_pinch).diameter ho
    (hsmall P P Q hq_pinch) (fun hm => hnoniso hm)
  exact LocalSpread.main_focal_from_local_spread (by omega) A hk hb hU hτ hu hint W hs he
    (hlocal hdense) hv

/-- Scalar arithmetic of curvature-bound rescaling: for `0 < κ₁ ≤ κ₂` and `K ∈ [-κ₂, -κ₁]`,
dividing by `κ₁` maps `K` into `[-(κ₂ / κ₁), -1]` with `1 ≤ κ₂ / κ₁`. -/
theorem curvature_rescaling {κ1 κ2 K : ℝ} (h1 : 0 < κ1) (h12 : κ1 ≤ κ2)
    (hK : K ∈ Icc (-κ2) (-κ1)) :
    K / κ1 ∈ Icc (-(κ2 / κ1)) (-1) ∧ 1 ≤ κ2 / κ1 := by
  refine ⟨⟨?_, ?_⟩, (one_le_div h1).mpr h12⟩
  · rw [← neg_div]; exact div_le_div_of_nonneg_right hK.1 h1.le
  · rw [div_le_iff₀ h1]; linarith [hK.2]

end MarkedFibres.Marked
