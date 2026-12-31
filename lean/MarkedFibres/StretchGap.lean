-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.ChainAngular
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Linear-map angular stretch gap (Lemma `stretchgap`)

Proves the analytic core of Lemma `stretchgap` (Section 16):
1. Pointwise separation bound for boundary directions at bounded pole distance `D`:
   from `R δ ≤ 2 D + 4 H + κ^{-1/2} sinh(√κ R) θ` with `R = (2 D + 4 H + 1) / δ`,
   deducing `θ ≥ √κ / sinh(√κ (2 D + 4 H + 1) / δ) > 0`.
2. Remote-pole angle decay `sin(θ/2) * sin(φ/2) ≤ exp(-r)` from the reciprocal
   Busemann inequalities `e^r sin^2(θ/2) ≤ e^β` and `e^r sin^2(φ/2) ≤ e^(-β)`.
3. Exact quadratic identity for any vector `w` and unit vector `u`:
   `‖w‖ - ⟨w, u⟩ = (1/2) ‖w‖ ‖u - w / ‖w‖‖^2` (for `w ≠ 0`).
4. Finite-dimensional equivalence of norms, compactness of the unit-mean linear-map sphere
   `{L : E →L[ℝ] F | ∫ ‖L (dir v)‖ ∂μ = 1}`, and subsequence extraction passing the
   alignment deficit `∫ (‖L v‖ - ⟨L v, u v⟩) ∂μ → 0` to a nonzero limiting linear map `L_∞`.
5. Removal of normalization (including `L = 0`) yielding
   `∫ ⟨L v, u(v)⟩ ≤ (1 - c m^((n+1)/2)) ∫ ‖L v‖`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace StretchGap

open Filter Set Real MeasureTheory
open scoped RealInnerProductSpace Topology

/-- Uniform angular separation at bounded pole distance `D` and source separation `δ > 0`:
choosing `R = (2 D + 4 H + 1) / δ`, any angle `θ ≥ 0` satisfying
`R δ ≤ 2 D + 4 H + κ^{-1/2} sinh(√κ R) θ` obeys an explicit positive lower bound. -/
theorem bounded_pole_separation {D H δ κ θ : ℝ}
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hδ : 0 < δ) (hκ : 1 ≤ κ)
    (hcomp : ((2 * D + 4 * H + 1) / δ) * δ ≤
      2 * D + 4 * H + (√κ)⁻¹ * Real.sinh (√κ * ((2 * D + 4 * H + 1) / δ)) * θ) :
    √κ / Real.sinh (√κ * ((2 * D + 4 * H + 1) / δ)) ≤ θ := by
  have hcancel : (2 * D + 4 * H + 1) / δ * δ = 2 * D + 4 * H + 1 := by field_simp
  rw [hcancel] at hcomp
  have hκ_pos : 0 < κ := by linarith
  have hsq_pos : 0 < √κ := Real.sqrt_pos.mpr hκ_pos
  have hR_pos : 0 < (2 * D + 4 * H + 1) / δ := by positivity
  have hsh_pos : 0 < Real.sinh (√κ * ((2 * D + 4 * H + 1) / δ)) := by
    rw [Real.sinh_eq]
    have hx : 0 < √κ * ((2 * D + 4 * H + 1) / δ) := mul_pos hsq_pos hR_pos
    have hlt : Real.exp (-(√κ * ((2 * D + 4 * H + 1) / δ))) <
        Real.exp (√κ * ((2 * D + 4 * H + 1) / δ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have h1 : 1 ≤ (√κ)⁻¹ * Real.sinh (√κ * ((2 * D + 4 * H + 1) / δ)) * θ := by linarith
  rw [div_le_iff₀ hsh_pos]
  have hmul := mul_le_mul_of_nonneg_left h1 hsq_pos.le
  have hrew : √κ * ((√κ)⁻¹ * Real.sinh (√κ * ((2 * D + 4 * H + 1) / δ)) * θ) =
      θ * Real.sinh (√κ * ((2 * D + 4 * H + 1) / δ)) := by
    field_simp
  linarith

/-- Remote-pole angle decay from the proof of Lemma `stretchgap`:
if `exp r * sin(θ/2)^2 ≤ exp β` and `exp r * sin(φ/2)^2 ≤ exp (-β)` with
`0 ≤ sin(θ/2)` and `0 ≤ sin(φ/2)`, then `sin(θ/2) * sin(φ/2) ≤ exp (-r)`. -/
theorem remote_pole_angle_decay {r β θ φ : ℝ}
    (hs1 : 0 ≤ Real.sin (θ / 2)) (hs2 : 0 ≤ Real.sin (φ / 2))
    (h1 : Real.exp r * Real.sin (θ / 2) ^ 2 ≤ Real.exp β)
    (h2 : Real.exp r * Real.sin (φ / 2) ^ 2 ≤ Real.exp (-β)) :
    Real.sin (θ / 2) * Real.sin (φ / 2) ≤ Real.exp (-r) := by
  have hprod := mul_le_mul h1 h2 (by positivity) (Real.exp_pos β).le
  have hR : Real.exp β * Real.exp (-β) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hR] at hprod
  have hL : Real.exp r * Real.sin (θ / 2) ^ 2 * (Real.exp r * Real.sin (φ / 2) ^ 2) =
      (Real.exp r * (Real.sin (θ / 2) * Real.sin (φ / 2))) ^ 2 := by ring
  rw [hL] at hprod
  have hnn : 0 ≤ Real.exp r * (Real.sin (θ / 2) * Real.sin (φ / 2)) := by positivity
  have hle1 : Real.exp r * (Real.sin (θ / 2) * Real.sin (φ / 2)) ≤ 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (-r)).le
  have hcancel : Real.exp (-r) * (Real.exp r * (Real.sin (θ / 2) * Real.sin (φ / 2))) =
      Real.sin (θ / 2) * Real.sin (φ / 2) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

/-- Exact quadratic identity on an inner product space:
for any `w ≠ 0` and unit vector `u` (`‖u‖ = 1`), putting `a = ‖w‖⁻¹ • w`,
`2 * (‖w‖ - ⟪w, u⟫) = ‖w‖ * ‖u - a‖^2`. -/
theorem norm_sub_inner_eq_half_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w u : E} (hw : w ≠ 0) (hu : ‖u‖ = 1) :
    2 * (‖w‖ - ⟪w, u⟫) = ‖w‖ * ‖u - (‖w‖⁻¹ • w)‖ ^ 2 := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have ha_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
  rw [norm_sub_sq_real, hu, ha_norm, inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- Nonnegativity of `‖w‖ - ⟪w, u⟫` for every vector `w` and unit vector `u` (`‖u‖ = 1`). -/
theorem inner_le_norm_of_unit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w u : E) (hu : ‖u‖ = 1) : ⟪w, u⟫ ≤ ‖w‖ := by
  have h := real_inner_le_norm w u
  rwa [hu, mul_one] at h

/-- Removing the normalization `∫ ‖L v‖ = 1` (including the zero map `L = 0`):
if every unit-mean linear map satisfies `∫ ⟨L v, u(v)⟩ ≤ (1 - γ) ∫ ‖L v‖`,
then EVERY linear map (including `L = 0`) satisfies the same inequality. -/
theorem stretchgap_unnormalized {S E F : Type} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (dir : S → E) (u : S → F) (_hu : ∀ v, ‖u v‖ = 1) (γ : ℝ)
    (hnorm : ∀ L : E →L[ℝ] F, Integrable (fun v => ‖L (dir v)‖) μ →
      (∫ v, ‖L (dir v)‖ ∂μ) = 1 →
      (∫ v, ⟪L (dir v), u v⟫ ∂μ) ≤ 1 - γ)
    (L : E →L[ℝ] F) (hintN : Integrable (fun v => ‖L (dir v)‖) μ)
    (_hintI : Integrable (fun v => ⟪L (dir v), u v⟫) μ) :
    (∫ v, ⟪L (dir v), u v⟫ ∂μ) ≤ (1 - γ) * ∫ v, ‖L (dir v)‖ ∂μ := by
  set I := ∫ v, ‖L (dir v)‖ ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun v => norm_nonneg _
  by_cases hI0 : I = 0
  · have hae : ∀ᵐ v ∂μ, ‖L (dir v)‖ = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun v => norm_nonneg _) hintN).mp hI0
    have hzero : ∀ᵐ v ∂μ, ⟪L (dir v), u v⟫ = 0 := hae.mono fun v hv => by
      rw [norm_eq_zero.mp hv, inner_zero_left]
    rw [integral_eq_zero_of_ae hzero, hI0, mul_zero]
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    let L' : E →L[ℝ] F := I⁻¹ • L
    have hL'_norm : ∀ v, ‖L' (dir v)‖ = I⁻¹ * ‖L (dir v)‖ := fun v => by
      simp [L', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hI_pos.le)]
    have hL'_int : Integrable (fun v => ‖L' (dir v)‖) μ := by
      simp_rw [hL'_norm]; exact hintN.const_mul I⁻¹
    have hL'_mean : (∫ v, ‖L' (dir v)‖ ∂μ) = 1 := by
      simp_rw [hL'_norm, integral_const_mul]
      exact inv_mul_cancel₀ hI_pos.ne'
    have hb := hnorm L' hL'_int hL'_mean
    have hL'_inner : (∫ v, ⟪L' (dir v), u v⟫ ∂μ) = I⁻¹ * ∫ v, ⟪L (dir v), u v⟫ ∂μ := by
      have : (fun v => ⟪L' (dir v), u v⟫) = fun v => I⁻¹ * ⟪L (dir v), u v⟫ := by
        ext v; simp [L', inner_smul_left]
      rw [this, integral_const_mul]
    rw [hL'_inner] at hb
    have hmul := mul_le_mul_of_nonneg_left hb hI_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hI_pos.ne', one_mul] at hmul
    linarith

/-- Lipschitz bound for the mean-norm functional `L ↦ ∫ ‖L (dir v)‖ ∂μ`:
`|∫ ‖L₁ (dir v)‖ ∂μ - ∫ ‖L₂ (dir v)‖ ∂μ| ≤ ‖L₁ - L₂‖ * ∫ ‖dir v‖ ∂μ`. -/
theorem meanNorm_sub_le {S E F : Type} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dir : S → E) (hdir : Integrable (fun v => ‖dir v‖) μ)
    (L1 L2 : E →L[ℝ] F)
    (h1 : Integrable (fun v => ‖L1 (dir v)‖) μ)
    (h2 : Integrable (fun v => ‖L2 (dir v)‖) μ) :
    |(∫ v, ‖L1 (dir v)‖ ∂μ) - (∫ v, ‖L2 (dir v)‖ ∂μ)| ≤
      ‖L1 - L2‖ * ∫ v, ‖dir v‖ ∂μ := by
  rw [← integral_sub h1 h2]
  calc |∫ v, (‖L1 (dir v)‖ - ‖L2 (dir v)‖) ∂μ|
      ≤ ∫ v, |‖L1 (dir v)‖ - ‖L2 (dir v)‖| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ v, ‖L1 - L2‖ * ‖dir v‖ ∂μ := by
        apply integral_mono (h1.sub h2).abs (hdir.const_mul _)
        intro v
        calc |‖L1 (dir v)‖ - ‖L2 (dir v)‖|
            ≤ ‖L1 (dir v) - L2 (dir v)‖ := abs_norm_sub_norm_le _ _
          _ = ‖(L1 - L2) (dir v)‖ := rfl
          _ ≤ ‖L1 - L2‖ * ‖dir v‖ := ContinuousLinearMap.le_opNorm (L1 - L2) (dir v)
    _ = ‖L1 - L2‖ * ∫ v, ‖dir v‖ ∂μ := integral_const_mul _ _

/-- Continuity of `L ↦ ∫ ‖L (dir v)‖ ∂μ` on `E →L[ℝ] F`. -/
theorem continuous_meanNorm {S E F : Type} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dir : S → E) (hdir : Integrable (fun v => ‖dir v‖) μ)
    (hint : ∀ L : E →L[ℝ] F, Integrable (fun v => ‖L (dir v)‖) μ) :
    Continuous (fun L : E →L[ℝ] F => ∫ v, ‖L (dir v)‖ ∂μ) := by
  rw [Metric.continuous_iff]
  intro L ε hε
  set M := ∫ v, ‖dir v‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg fun v => norm_nonneg _
  refine ⟨ε / (M + 1), by positivity, ?_⟩
  intro L' hdist
  rw [Real.dist_eq]
  have hle := meanNorm_sub_le dir hdir L' L (hint L') (hint L)
  rw [← dist_eq_norm] at hle
  have hM1 : 0 < M + 1 := by linarith
  have hmul : dist L' L * M < ε / (M + 1) * (M + 1) := by
    have h1 : dist L' L * M ≤ dist L' L * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    have h2 : dist L' L * (M + 1) < ε / (M + 1) * (M + 1) :=
      mul_lt_mul_of_pos_right hdist hM1
    linarith
  rw [div_mul_cancel₀ _ hM1.ne'] at hmul
  linarith

/-- Finite-dimensional equivalence of norms in Lemma `stretchgap`:
if `E, F` are finite-dimensional and every nonzero `L : E →L[ℝ] F` has `0 < ∫ ‖L (dir v)‖ ∂μ`,
then there is `c > 0` such that `c * ‖L‖ ≤ ∫ ‖L (dir v)‖ ∂μ` for all `L : E →L[ℝ] F`. -/
theorem norm_equiv_meanNorm {S E F : Type} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dir : S → E) (hdir : Integrable (fun v => ‖dir v‖) μ)
    (hint : ∀ L : E →L[ℝ] F, Integrable (fun v => ‖L (dir v)‖) μ)
    (hpos : ∀ L : E →L[ℝ] F, L ≠ 0 → 0 < ∫ v, ‖L (dir v)‖ ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : E →L[ℝ] F, c * ‖L‖ ≤ ∫ v, ‖L (dir v)‖ ∂μ := by
  by_cases htriv : ∀ L : E →L[ℝ] F, L = 0
  · refine ⟨1, zero_lt_one, fun L => ?_⟩
    rw [htriv L, norm_zero, mul_zero]
    exact integral_nonneg fun _ => norm_nonneg _
  · push Not at htriv
    obtain ⟨L0, hL0⟩ := htriv
    have hne_sph : (Metric.sphere (0 : E →L[ℝ] F) 1).Nonempty := by
      refine ⟨‖L0‖⁻¹ • L0, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hL0)]
    have hcomp : IsCompact (Metric.sphere (0 : E →L[ℝ] F) 1) := isCompact_sphere 0 1
    have hcont := continuous_meanNorm dir hdir hint
    obtain ⟨Lmin, hLmin_mem, hLmin_le⟩ := hcomp.exists_isMinOn hne_sph hcont.continuousOn
    have hLmin_norm : ‖Lmin‖ = 1 := by simpa [Metric.mem_sphere] using hLmin_mem
    have hLmin_ne : Lmin ≠ 0 := by intro h; rw [h, norm_zero] at hLmin_norm; norm_num at hLmin_norm
    set c := ∫ v, ‖Lmin (dir v)‖ ∂μ
    have hc : 0 < c := hpos Lmin hLmin_ne
    refine ⟨c, hc, fun L => ?_⟩
    by_cases hL0' : L = 0
    · rw [hL0', norm_zero, mul_zero]; exact integral_nonneg fun _ => norm_nonneg _
    · have hLn_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL0'
      let uL : E →L[ℝ] F := ‖L‖⁻¹ • L
      have huL_mem : uL ∈ Metric.sphere (0 : E →L[ℝ] F) 1 := by
        simp [uL, norm_smul, inv_mul_cancel₀ hLn_pos.ne']
      have hmin : c ≤ ∫ v, ‖uL (dir v)‖ ∂μ := hLmin_le huL_mem
      have hscale : (∫ v, ‖uL (dir v)‖ ∂μ) = ‖L‖⁻¹ * ∫ v, ‖L (dir v)‖ ∂μ := by
        have hpt : (fun v => ‖uL (dir v)‖) = fun v => ‖L‖⁻¹ * ‖L (dir v)‖ := by
          ext v; simp [uL, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLn_pos.le)]
        rw [hpt, integral_const_mul]
      rw [hscale] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hLn_pos.le
      have hR : ‖L‖⁻¹ * (∫ v, ‖L (dir v)‖ ∂μ) * ‖L‖ = ∫ v, ‖L (dir v)‖ ∂μ := by
        rw [mul_comm (‖L‖⁻¹), mul_assoc, inv_mul_cancel₀ hLn_pos.ne', mul_one]
      linarith

/-- Compactness of the unit-mean linear-map sphere `{L : E →L[ℝ] F | ∫ ‖L (dir v)‖ ∂μ = 1}`
in finite dimensions (`Lemma stretchgap`). -/
theorem isCompact_unit_mean {S E F : Type} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dir : S → E) (hdir : Integrable (fun v => ‖dir v‖) μ)
    (hint : ∀ L : E →L[ℝ] F, Integrable (fun v => ‖L (dir v)‖) μ)
    (hpos : ∀ L : E →L[ℝ] F, L ≠ 0 → 0 < ∫ v, ‖L (dir v)‖ ∂μ) :
    IsCompact {L : E →L[ℝ] F | (∫ v, ‖L (dir v)‖ ∂μ) = 1} := by
  obtain ⟨c, hc, hce⟩ := norm_equiv_meanNorm dir hdir hint hpos
  have hclosed : IsClosed {L : E →L[ℝ] F | (∫ v, ‖L (dir v)‖ ∂μ) = 1} :=
    isClosed_eq (continuous_meanNorm dir hdir hint) continuous_const
  have hbdd : Bornology.IsBounded {L : E →L[ℝ] F | (∫ v, ‖L (dir v)‖ ∂μ) = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨c⁻¹, fun L hL => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hL' : (∫ v, ‖L (dir v)‖ ∂μ) = 1 := hL
    have h1 : c * ‖L‖ ≤ 1 := hL' ▸ hce L
    have h2 : ‖L‖ ≤ c⁻¹ * 1 := (le_inv_mul_iff₀ hc).mpr h1
    simpa only [mul_one] using h2
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Subsequence extraction and `L¹` alignment passage for Lemma `stretchgap`:
given any sequence `L_j : E →L[ℝ] F` of unit mean (`∫ ‖L_j (dir v)‖ ∂μ = 1`) and unit-vector
maps `u_j : S → F` whose alignment deficit `ε_j = ∫ (‖L_j (dir v)‖ - ⟨L_j (dir v), u_j v⟩) ∂μ → 0`,
there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a nonzero limit `L_∞ : E →L[ℝ] F`
with `∫ ‖L_∞ (dir v)‖ ∂μ = 1` such that `L (φ k) → L_∞` and
`∫ (‖L_∞ (dir v)‖ - ⟨L_∞ (dir v), u (φ k) v⟩) ∂μ → 0`. -/
theorem extract_limit_of_unit_mean {S E F : Type} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (dir : S → E) (hdir : Integrable (fun v => ‖dir v‖) μ)
    (hint : ∀ L : E →L[ℝ] F, Integrable (fun v => ‖L (dir v)‖) μ)
    (hpos : ∀ L : E →L[ℝ] F, L ≠ 0 → 0 < ∫ v, ‖L (dir v)‖ ∂μ)
    (L : ℕ → (E →L[ℝ] F)) (u : ℕ → S → F)
    (hu : ∀ j v, ‖u j v‖ = 1)
    (hmean : ∀ j, (∫ v, ‖L j (dir v)‖ ∂μ) = 1)
    (hintI : ∀ (j : ℕ) (M : E →L[ℝ] F), Integrable (fun v => ⟪M (dir v), u j v⟫) μ)
    (heps : Tendsto (fun j => ∫ v, (‖L j (dir v)‖ - ⟪L j (dir v), u j v⟫) ∂μ) atTop (𝓝 0)) :
    ∃ (Linf : E →L[ℝ] F) (φ : ℕ → ℕ),
      StrictMono φ ∧ Linf ≠ 0 ∧ (∫ v, ‖Linf (dir v)‖ ∂μ) = 1 ∧
      Tendsto (L ∘ φ) atTop (𝓝 Linf) ∧
      Tendsto (fun k => ∫ v, (‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) ∂μ) atTop (𝓝 0) := by
  have hcomp := isCompact_unit_mean dir hdir hint hpos
  obtain ⟨Linf, hLinf_mem, φ, hφ_mono, hL_tend⟩ := hcomp.tendsto_subseq hmean
  have hLinf_mean : (∫ v, ‖Linf (dir v)‖ ∂μ) = 1 := hLinf_mem
  have hLinf_ne : Linf ≠ 0 := by
    intro h0
    simp [h0] at hLinf_mean
  refine ⟨Linf, φ, hφ_mono, hLinf_ne, hLinf_mean, hL_tend, ?_⟩
  -- Compare ∫ (‖Linf v‖ - ⟨Linf v, u_{φ k} v⟩) with ε_{φ k}
  have heps_sub : Tendsto (fun k => ∫ v, (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫) ∂μ)
      atTop (𝓝 0) := heps.comp hφ_mono.tendsto_atTop
  have hnorm_tend : Tendsto (fun k => 2 * ‖Linf - L (φ k)‖ * ∫ v, ‖dir v‖ ∂μ) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k => ‖Linf - L (φ k)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => dist (L (φ k)) Linf) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hL_tend
      refine h1.congr fun k => ?_
      rw [dist_comm, dist_eq_norm]
    simpa using (hdiff.const_mul 2).mul_const (∫ v, ‖dir v‖ ∂μ)
  have hbound : ∀ k, |(∫ v, (‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) ∂μ) -
      (∫ v, (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫) ∂μ)| ≤
      2 * ‖Linf - L (φ k)‖ * ∫ v, ‖dir v‖ ∂μ := by
    intro k
    have hInt1 : Integrable (fun v => ‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) μ :=
      (hint Linf).sub (hintI (φ k) Linf)
    have hInt2 : Integrable (fun v => ‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫) μ :=
      (hint (L (φ k))).sub (hintI (φ k) (L (φ k)))
    rw [← integral_sub hInt1 hInt2]
    calc |∫ v, ((‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) -
            (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫)) ∂μ|
        ≤ ∫ v, |(‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) -
            (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ v, (2 * ‖Linf - L (φ k)‖) * ‖dir v‖ ∂μ := by
          apply integral_mono (hInt1.sub hInt2).abs (hdir.const_mul _)
          intro v
          have hrew : (‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) -
              (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫) =
              (‖Linf (dir v)‖ - ‖L (φ k) (dir v)‖) - ⟪(Linf - L (φ k)) (dir v), u (φ k) v⟫ := by
            change (‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) -
              (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫) =
              (‖Linf (dir v)‖ - ‖L (φ k) (dir v)‖) - ⟪Linf (dir v) - L (φ k) (dir v), u (φ k) v⟫
            rw [inner_sub_left]; ring
          change |(‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) -
              (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫)| ≤ 2 * ‖Linf - L (φ k)‖ * ‖dir v‖
          rw [hrew]
          have h1 : |‖Linf (dir v)‖ - ‖L (φ k) (dir v)‖| ≤ ‖Linf - L (φ k)‖ * ‖dir v‖ :=
            (abs_norm_sub_norm_le _ _).trans (ContinuousLinearMap.le_opNorm (Linf - L (φ k)) (dir v))
          have h2 : |⟪(Linf - L (φ k)) (dir v), u (φ k) v⟫| ≤ ‖Linf - L (φ k)‖ * ‖dir v‖ := by
            calc |⟪(Linf - L (φ k)) (dir v), u (φ k) v⟫|
                ≤ ‖(Linf - L (φ k)) (dir v)‖ * ‖u (φ k) v‖ := abs_real_inner_le_norm _ _
              _ = ‖(Linf - L (φ k)) (dir v)‖ := by rw [hu (φ k) v, mul_one]
              _ ≤ ‖Linf - L (φ k)‖ * ‖dir v‖ := ContinuousLinearMap.le_opNorm (Linf - L (φ k)) (dir v)
          have htri : |(‖Linf (dir v)‖ - ‖L (φ k) (dir v)‖) -
              ⟪(Linf - L (φ k)) (dir v), u (φ k) v⟫| ≤
              |‖Linf (dir v)‖ - ‖L (φ k) (dir v)‖| + |⟪(Linf - L (φ k)) (dir v), u (φ k) v⟫| :=
            abs_sub _ _
          linarith
      _ = 2 * ‖Linf - L (φ k)‖ * ∫ v, ‖dir v‖ ∂μ := integral_const_mul _ _
  have hdiff_zero : Tendsto (fun k =>
      (∫ v, (‖Linf (dir v)‖ - ⟪Linf (dir v), u (φ k) v⟫) ∂μ) -
      (∫ v, (‖L (φ k) (dir v)‖ - ⟪L (φ k) (dir v), u (φ k) v⟫) ∂μ)) atTop (𝓝 0) :=
    squeeze_zero_norm hbound hnorm_tend
  simpa using hdiff_zero.add heps_sub

/-- Singular-limit extraction from vanishing least singular value (Lemma `stretchgap`):
if a sequence `L_j : E →L[ℝ] F` of unit mean (`∫ ‖L_j (dir v)‖ ∂μ = 1`) has alignment deficit
`ε_j → 0` and unit vectors `e_j` (`‖e_j‖ = 1`) with `‖L_j e_j‖ → 0`, then passing to a further
subsequence yields a nonzero SINGULAR limit `L_∞` (`L_∞ e_∞ = 0` for a unit vector `e_∞`)
with `∫ ‖L_∞ (dir v)‖ ∂μ = 1` and `∫ (‖L_∞ (dir v)‖ - ⟨L_∞ (dir v), u (ψ k) v⟩) ∂μ → 0`. -/
theorem singular_limit_of_vanishing_min_sv {S E F : Type} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (dir : S → E) (hdir : Integrable (fun v => ‖dir v‖) μ)
    (hint : ∀ L : E →L[ℝ] F, Integrable (fun v => ‖L (dir v)‖) μ)
    (hpos : ∀ L : E →L[ℝ] F, L ≠ 0 → 0 < ∫ v, ‖L (dir v)‖ ∂μ)
    (L : ℕ → (E →L[ℝ] F)) (u : ℕ → S → F) (e : ℕ → E)
    (hu : ∀ j v, ‖u j v‖ = 1)
    (hmean : ∀ j, (∫ v, ‖L j (dir v)‖ ∂μ) = 1)
    (hintI : ∀ (j : ℕ) (M : E →L[ℝ] F), Integrable (fun v => ⟪M (dir v), u j v⟫) μ)
    (heps : Tendsto (fun j => ∫ v, (‖L j (dir v)‖ - ⟪L j (dir v), u j v⟫) ∂μ) atTop (𝓝 0))
    (he_unit : ∀ j, ‖e j‖ = 1)
    (hsv : Tendsto (fun j => ‖L j (e j)‖) atTop (𝓝 0)) :
    ∃ (Linf : E →L[ℝ] F) (einf : E) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Linf ≠ 0 ∧ ‖einf‖ = 1 ∧ Linf einf = 0 ∧
      (∫ v, ‖Linf (dir v)‖ ∂μ) = 1 ∧
      Tendsto (L ∘ ψ) atTop (𝓝 Linf) ∧
      Tendsto (fun k => ∫ v, (‖Linf (dir v)‖ - ⟪Linf (dir v), u (ψ k) v⟫) ∂μ) atTop (𝓝 0) := by
  obtain ⟨Linf, φ, hφ_mono, hLinf_ne, hLinf_mean, hL_tend, halign_tend⟩ :=
    extract_limit_of_unit_mean dir hdir hint hpos L u hu hmean hintI heps
  have hcomp_sph : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have he_mem : ∀ k, e (φ k) ∈ Metric.sphere (0 : E) 1 := fun k => by
    simp [he_unit (φ k)]
  obtain ⟨einf, heinf_mem, η, hη_mono, he_tend⟩ := hcomp_sph.tendsto_subseq he_mem
  have heinf_norm : ‖einf‖ = 1 := by simpa using heinf_mem
  let ψ : ℕ → ℕ := φ ∘ η
  have hψ_mono : StrictMono ψ := hφ_mono.comp hη_mono
  have hLψ : Tendsto (L ∘ ψ) atTop (𝓝 Linf) := hL_tend.comp hη_mono.tendsto_atTop
  have halignψ : Tendsto (fun k => ∫ v, (‖Linf (dir v)‖ - ⟪Linf (dir v), u (ψ k) v⟫) ∂μ)
      atTop (𝓝 0) := halign_tend.comp hη_mono.tendsto_atTop
  have hsvψ : Tendsto (fun k => ‖L (ψ k) (e (ψ k))‖) atTop (𝓝 0) :=
    hsv.comp hψ_mono.tendsto_atTop
  have heval_tend : Tendsto (fun k => L (ψ k) (e (ψ k))) atTop (𝓝 (Linf einf)) := by
    have hpair : Tendsto (fun k => (L (ψ k), e (ψ k))) atTop (𝓝 (Linf, einf)) :=
      hLψ.prodMk_nhds he_tend
    exact (isBoundedBilinearMap_apply.continuous.tendsto (Linf, einf)).comp hpair
  have hnorm_eq : ‖Linf einf‖ = 0 :=
    tendsto_nhds_unique (heval_tend.norm) hsvψ
  exact ⟨Linf, einf, ψ, hψ_mono, hLinf_ne, heinf_norm, norm_eq_zero.mp hnorm_eq,
    hLinf_mean, hLψ, halignψ⟩

/-- Uniform Lipschitz bound for the odd spherical reparametrization `A(v) = L v / ‖L v‖`
(`Lemma stretchgap`): if `σ * ‖x‖ ≤ ‖L x‖` for all `x` (`σ > 0`), then for any unit vectors
`‖x‖ = 1, ‖y‖ = 1`, `‖‖L x‖⁻¹ • L x - ‖L y‖⁻¹ • L y‖ ≤ (2 * ‖L‖ / σ) * ‖x - y‖`. -/
theorem unit_normalize_lipschitz {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {σ : ℝ} (hσ : 0 < σ)
    (hlow : ∀ x : E, σ * ‖x‖ ≤ ‖L x‖)
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖‖L x‖⁻¹ • L x - ‖L y‖⁻¹ • L y‖ ≤ (2 * ‖L‖ / σ) * ‖x - y‖ := by
  have hLx : σ ≤ ‖L x‖ := by simpa [hx] using hlow x
  have hLy : σ ≤ ‖L y‖ := by simpa [hy] using hlow y
  have hLx_pos : 0 < ‖L x‖ := lt_of_lt_of_le hσ hLx
  have hLy_pos : 0 < ‖L y‖ := lt_of_lt_of_le hσ hLy
  have hsplit : ‖L x‖⁻¹ • L x - ‖L y‖⁻¹ • L y =
      ‖L x‖⁻¹ • (L x - L y) + (‖L x‖⁻¹ - ‖L y‖⁻¹) • L y := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have htri := norm_add_le (‖L x‖⁻¹ • (L x - L y)) ((‖L x‖⁻¹ - ‖L y‖⁻¹) • L y)
  have h1 : ‖‖L x‖⁻¹ • (L x - L y)‖ ≤ (‖L‖ / σ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLx_pos.le), ← map_sub]
    have ha : ‖L (x - y)‖ ≤ ‖L‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm L (x - y)
    have hb : ‖L x‖⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ hLx
    have hc : ‖L x‖⁻¹ * ‖L (x - y)‖ ≤ σ⁻¹ * (‖L‖ * ‖x - y‖) :=
      mul_le_mul hb ha (norm_nonneg _) (inv_nonneg.mpr hσ.le)
    calc ‖L x‖⁻¹ * ‖L (x - y)‖ ≤ σ⁻¹ * (‖L‖ * ‖x - y‖) := hc
      _ = (‖L‖ / σ) * ‖x - y‖ := by ring
  have h2 : ‖(‖L x‖⁻¹ - ‖L y‖⁻¹) • L y‖ ≤ (‖L‖ / σ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : ‖L x‖⁻¹ - ‖L y‖⁻¹ = (‖L y‖ - ‖L x‖) / (‖L x‖ * ‖L y‖) := by
      field_simp [hLx_pos.ne', hLy_pos.ne']
    rw [hinv, abs_div, abs_of_pos (mul_pos hLx_pos hLy_pos)]
    have hsimp : |‖L y‖ - ‖L x‖| / (‖L x‖ * ‖L y‖) * ‖L y‖ = |‖L y‖ - ‖L x‖| / ‖L x‖ := by
      field_simp [hLy_pos.ne']
    rw [hsimp]
    have ha : |‖L y‖ - ‖L x‖| ≤ ‖L‖ * ‖x - y‖ := by
      calc |‖L y‖ - ‖L x‖| = |‖L x‖ - ‖L y‖| := abs_sub_comm _ _
        _ ≤ ‖L x - L y‖ := abs_norm_sub_norm_le _ _
        _ = ‖L (x - y)‖ := by rw [← map_sub]
        _ ≤ ‖L‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm L (x - y)
    calc |‖L y‖ - ‖L x‖| / ‖L x‖
        ≤ (‖L‖ * ‖x - y‖) / ‖L x‖ := div_le_div_of_nonneg_right ha hLx_pos.le
      _ ≤ (‖L‖ * ‖x - y‖) / σ := div_le_div_of_nonneg_left (by positivity) hσ hLx
      _ = (‖L‖ / σ) * ‖x - y‖ := by ring
  have hsum : (2 * ‖L‖ / σ) * ‖x - y‖ = (‖L‖ / σ) * ‖x - y‖ + (‖L‖ / σ) * ‖x - y‖ := by ring
  linarith

/-- Non-vacuous witness: in `ℝ`, `w = 2, u = -1` gives `2 * (2 - (-2)) = 2 * ‖-1 - 1‖^2 = 8`. -/
theorem witness_quadratic_identity :
    2 * (‖(2 : ℝ)‖ - ⟪(2 : ℝ), (-1 : ℝ)⟫) = ‖(2 : ℝ)‖ * ‖(-1 : ℝ) - (‖(2 : ℝ)‖⁻¹ • (2 : ℝ))‖ ^ 2 :=
  norm_sub_inner_eq_half_sq (by norm_num) (by norm_num)

end StretchGap
end MarkedFibres
