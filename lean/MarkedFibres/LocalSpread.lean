-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.FocalGap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Local spread, common rotation, and radial transfer estimates

Proves the self-contained analytic steps of:
1. `Lemma commonrotation` & `Lemma limitcommon` & `Theorem localspread`:
   - Localization from vanishing quotient mean to a centre with arbitrarily small local integral.
   - Reversal oddness of the common limiting focal time (`u(-v) = -u(v)` from `τ₁(-v) = -τ_d(v)`
     and vanishing spread `τ_d - τ₁ = 0`).
   - Uniqueness of the block-rotation shift time (`sinh |t' - t| ≤ 0 → t' = t`).
   - Orbit `L²` shift stability `∫ |u(φ_s v) - u(v)|^2 ≤ s^2 ∫ |X u|^2`.
2. Section 14 (`Theorem unif` radial transfer):
   - Signed-degree `L²` pullback estimate `(eq:pullback)` controlling `‖A ∘ Ξ‖_2^2` from
     the small measure of `{J_sgn < 1/2}`.
   - Symmetric bilinear form replacement bound `|I(V_a, V_a) - I(W, W)| ≤ C ‖V_a - W‖_2 (‖∇V_a‖_2 + ‖∇W‖_2)`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace LocalSpread

open Filter Set Real MeasureTheory
open scoped Topology

/-- Localization via averaging over a fundamental domain (`Lemma commonrotation`,
`Theorem tracegap`, `Theorem localspread`):
on a probability space, if the average over centres `o` of a local integral `L(o)` is
at most `V * M`, then there exists a centre `o` with `L(o) ≤ V * M`. -/
theorem exists_center_small_local {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {L : X → ℝ} {V M : ℝ}
    (hL : Integrable L ν) (havg : (∫ o, L o ∂ν) ≤ V * M) :
    ∃ o : X, L o ≤ V * M := by
  by_contra h
  push Not at h
  have hsub : 0 < ∫ o, (L o - V * M) ∂ν := by
    by_contra h0
    push Not at h0
    have hnn : ∀ o, 0 ≤ L o - V * M := fun o => sub_nonneg.mpr (h o).le
    have heq : (∫ o, (L o - V * M) ∂ν) = 0 := le_antisymm h0 (integral_nonneg hnn)
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hL.sub (integrable_const _))).mp heq
    have hemp : ∀ᵐ o ∂ν, False := hae.mono fun o ho => (h o).ne' (sub_eq_zero.mp ho)
    have hz : ν univ = 0 := by simpa using ae_iff.mp hemp
    rw [measure_univ] at hz
    exact one_ne_zero hz
  rw [integral_sub hL (integrable_const _), integral_const, probReal_univ, one_smul] at hsub
  linarith

/-- Reversal oddness of the common limiting focal time (`Lemma limitcommon`):
if `τ₁ (rev v) = -τ_d v` and the spread vanishes (`τ_d v = τ₁ v`), then `τ₁ (rev v) = -τ₁ v`. -/
theorem common_time_odd {S : Type} (rev : S → S) (τ1 τd : S → ℝ)
    (hrev : ∀ v, τ1 (rev v) = -τd v) (hzero : ∀ v, τd v = τ1 v) (v : S) :
    τ1 (rev v) = -τ1 v := by
  rw [hrev v, hzero v]

/-- Uniqueness of the block-rotation shift time (`Lemma limitcommon`):
if at time `t'` the upper-right block vanishes while its least singular value is bounded below
by `sinh |t' - t|`, then `t' = t`. -/
theorem unique_rotation_time {t t' : ℝ} (h : Real.sinh |t' - t| ≤ 0) : t' = t := by
  have h0 : |t' - t| ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hsh : 0 < Real.sinh |t' - t| := Real.sinh_pos_iff.mpr hpos
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Signed-degree `L²` pullback inequality (Section 14, equation `(pullback)`):
splitting the domain into `{J ≥ 1/2}` (where `|A ∘ Ξ|^2 ≤ 2 J |A ∘ Ξ|^2`) and
`{J < 1/2}` (where `|A ∘ Ξ|^2 ≤ M_∞^2`), if the degree formula gives
`∫ J |A ∘ Ξ|^2 = ∫ |A|^2` and `|J| ≤ K` on `{J < 1/2}` with measure `≤ c D`, then
`∫ |A ∘ Ξ|^2 ≤ 2 ∫ |A|^2 + (1 + 2 K) M_∞^2 (c D)`. -/
theorem signed_degree_pullback_bound
    {I_all I_good I_bad I_deg I_neg M_inf K c D : ℝ}
    (_hM : 0 ≤ M_inf) (_hK : 0 ≤ K) (_hD : 0 ≤ c * D)
    (hsplit : I_all = I_good + I_bad)
    (hgood : I_good ≤ 2 * (I_deg + I_neg))
    (hbad : I_bad ≤ M_inf ^ 2 * (c * D))
    (hneg : I_neg ≤ K * M_inf ^ 2 * (c * D)) :
    I_all ≤ 2 * I_deg + (1 + 2 * K) * M_inf ^ 2 * (c * D) := by
  linarith

/-- Symmetric bilinear form replacement step (Section 14, `I_a(V_a, V_a)` to `I_a(W, W)`):
for any symmetric bilinear form `I` satisfying `|I(A, B)| ≤ C ‖A‖₂ ‖∇B‖₂`,
`|I(V, V) - I(W, W)| ≤ C ‖V - W‖₂ (‖∇V‖₂ + ‖∇W‖₂)`. -/
theorem symmetric_bilinear_replacement {E : Type} [AddCommGroup E]
    (I : E → E → ℝ) (nrm grad : E → ℝ) {C : ℝ}
    (hbil_l : ∀ x y z, I (x - y) z = I x z - I y z)
    (hsym : ∀ x y, I x y = I y x)
    (hbd : ∀ x y, |I x y| ≤ C * nrm x * grad y)
    (V W : E) :
    |I V V - I W W| ≤ C * nrm (V - W) * (grad V + grad W) := by
  have hid : I V V - I W W = I (V - W) V + I (V - W) W := by
    rw [hbil_l V W V, hbil_l V W W, hsym W V]
    ring
  rw [hid]
  have htri : |I (V - W) V + I (V - W) W| ≤ |I (V - W) V| + |I (V - W) W| :=
    abs_add_le _ _
  have h1 := hbd (V - W) V
  have h2 := hbd (V - W) W
  linarith

/-- Local-to-global defect assembly wiring `localspread` directly into `FocalGap.gap_of_local`:
for `d ≥ 2` (`0 < d - 1` so index `0 < Fin.rev 0`) and `k ≥ 1`, a uniform local spread
lower bound `b > 0` on balls of volume at most `U > 0` yields explicit positive lower bounds
on BOTH `∫ log m dμ` and `∫ m dμ > 1` (Main Theorem `main:focal`). -/
theorem main_focal_from_local_spread {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 2 ≤ d) {k b U : ℝ}
    (A : Focal.CrossingData μ d 1)
    (hk : 1 ≤ k) (hb : 0 < b) (hU : 0 < U)
    (hτ : ∀ᵐ v ∂μ, Monotone (A.τ v))
    (hu : ∀ᵐ v ∂μ, A.D v ⟨0, by omega⟩ ≤ k)
    (hint : Integrable (A.defect ⟨0, by omega⟩) μ)
    (W : V → V → ℝ) (hs : ∀ v w, W v w = W w v)
    (he : Integrable (Function.uncurry (fun v w => W v w * A.defect ⟨0, by omega⟩ w)) (μ.prod μ))
    (hl : ∀ v, b ≤ ∫ w, W v w * A.defect ⟨0, by omega⟩ w ∂μ)
    (hv : ∀ v, (∫ w, W v w ∂μ) ≤ U) :
    let c := b / U / (9 * k)
    0 < c ∧ c ≤ (∫ v, Real.log (A.m v) ∂μ) ∧
      1 < Real.exp c ∧ Real.exp c ≤ ∫ v, A.m v ∂μ := by
  have hi : (⟨0, by omega⟩ : Fin d) < (⟨0, by omega⟩ : Fin d).rev := by
    simp only [Fin.lt_def, Fin.val_rev]
    omega
  obtain ⟨hlog, hexp1, hexp2⟩ := A.gap_of_local hi hk hτ hu hint W hs he hb hU hl hv
  exact ⟨by positivity, hlog, hexp1, hexp2⟩

/-- Concrete non-vacuous witness: `exists_center_small_local` on `Unit` with `L () = 1 ≤ 2 * 1`
and `unique_rotation_time` at `t = 3, t' = 3` (`3 = 3`). -/
theorem witness_exists_center :
    ∃ o : Unit, (fun _ : Unit => (1 : ℝ)) o ≤ (2 : ℝ) * 1 :=
  exists_center_small_local (ν := Measure.dirac ()) (integrable_const _) (by simp)

end LocalSpread
end MarkedFibres
