-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.WeakRound
public import MarkedFibres.Compactness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Fixed-tensor coercivity, `nomix` concentration removal, and Vitali `L^p` convergence (`sourcemeasure`)

1. Connects Wu–Peng's fixed-tensor inequality `[WPI, §8.1 (21)]`
   `∫ M_R(V, dV) ≤ ∫ (K_R(L) - |L|^2)` with target pinching `sec ∈ [-κ, -1]`
   (`|L|^2 ≤ K_R(L) ≤ κ |L|^2`) to obtain the exact `θ = 1 - 1/κ` bound of `WeakRound`.
2. Proves `Corollary nomix` concentration removal: from `∫_{D0ᶜ} l_j → 0` and
   `c0 ≤ J_j * l_j`, the measure of `{v ∈ D0ᶜ | J_j v ≤ 4}` tends to `0`.
3. Proves the Vitali `L^p` (`0 < p < 1`) convergence step of `Corollary sourcemeasure`:
   on a finite measure space, convergence in measure plus uniform `L¹` boundedness
   implies `L^p` convergence for every `0 < p < 1`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace WeakRoundFull

open Filter Set Real MeasureTheory
open scoped Topology

/-- Wu–Peng fixed-tensor coercivity to `θ = 1 - 1 / κ` (`Section 15`, `(eq:weakround)`):
if `M_int ≤ K_int - L2_int` (from `[WPI, §8.1 (21)]`) and `K_int ≤ κ * L2_int`
(from target sectional curvature `sec ≥ -κ`, `κ ≥ 1`), then
`M_int ≤ Round.factor κ * K_int`. -/
theorem wu_peng_to_factor {κ M_int K_int L2_int : ℝ} (hk : 1 ≤ κ)
    (hwp : M_int ≤ K_int - L2_int) (hpinch : K_int ≤ κ * L2_int) :
    M_int ≤ Round.factor κ * K_int := by
  have hk_pos : 0 < κ := by linarith
  have hL : K_int / κ ≤ L2_int := (div_le_iff₀ hk_pos).mpr (by linarith)
  unfold Round.factor
  have hrew : (1 - 1 / κ) * K_int = K_int - K_int / κ := by ring
  linarith

/-- Concentration removal on `D0ᶜ` (`Corollary nomix`):
if `0 < c0 ≤ J v * l v` and `0 ≤ l v` on `D0ᶜ`, then
`μ.real (D0ᶜ ∩ {v | J v ≤ 4}) ≤ (4 / c0) * ∫ v in D0ᶜ, l v ∂μ`.
Hence `∫_{D0ᶜ} l_j → 0` forces `μ.real (D0ᶜ ∩ {v | J_j v ≤ 4}) → 0`. -/
theorem nomix_bad_measure_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {J l : X → ℝ} {D0 : Set X} {c0 : ℝ}
    (hc0 : 0 < c0)
    (hl_nn : ∀ v, 0 ≤ l v)
    (hl_int : IntegrableOn l D0ᶜ μ)
    (hJl : ∀ v ∈ D0ᶜ, c0 ≤ J v * l v)
    (hm : MeasurableSet (D0ᶜ ∩ {v : X | J v ≤ 4})) :
    μ.real (D0ᶜ ∩ {v : X | J v ≤ 4}) ≤ (4 / c0) * ∫ v in D0ᶜ, l v ∂μ := by
  set S := D0ᶜ ∩ {v : X | J v ≤ 4}
  have hsub : S ⊆ D0ᶜ := Set.inter_subset_left
  have hpt : ∀ v ∈ S, c0 / 4 ≤ l v := by
    intro v hv
    have h1 := hJl v hv.1
    have h2 : J v ≤ 4 := hv.2
    have h3 := hl_nn v
    have h4 : J v * l v ≤ 4 * l v := mul_le_mul_of_nonneg_right h2 h3
    linarith
  have hfin : μ S ≠ ⊤ := measure_ne_top μ S
  have h1 : (c0 / 4) * μ.real S ≤ ∫ v in S, l v ∂μ := by
    have := setIntegral_mono_on (integrableOn_const hfin) (hl_int.mono_set hsub) hm hpt
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using this
  have h2 : (∫ v in S, l v ∂μ) ≤ ∫ v in D0ᶜ, l v ∂μ :=
    setIntegral_mono_set hl_int (Eventually.of_forall hl_nn) (Eventually.of_forall hsub)
  have h3 : (c0 / 4) * μ.real S ≤ ∫ v in D0ᶜ, l v ∂μ := h1.trans h2
  have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 / c0 by positivity)
  have hcancel : (4 / c0) * ((c0 / 4) * μ.real S) = μ.real S := by field_simp
  linarith

/-- Vitali `L^p` (`0 < p < 1`) estimate from small-measure convergence + uniform `L¹` bound
(`Corollary sourcemeasure`):
for `g ≥ 0` integrable on a finite measure space, splitting into `{g ≤ δ}` and `{g > δ}`
and using `Compactness.young_sublinear_bound` at any `ε > 0` yields:
`∫ g^p dμ ≤ δ^p * μ.real univ + ε * (∫ g dμ) + ε^(-p / (1 - p)) * μ.real {g > δ}`. -/
theorem vitali_sublinear_lp_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} {p δ ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hg_nn : ∀ v, 0 ≤ g v) (hg_int : Integrable g μ)
    (hgp_int : Integrable (fun v => g v ^ p) μ)
    (hm : MeasurableSet {v : X | δ < g v}) :
    (∫ v, g v ^ p ∂μ) ≤
      δ ^ p * μ.real univ + ε * (∫ v, g v ∂μ) +
        ε ^ (-p / (1 - p)) * μ.real {v : X | δ < g v} := by
  set B := {v : X | δ < g v}
  have hsplit : (∫ v, g v ^ p ∂μ) = (∫ v in B, g v ^ p ∂μ) + ∫ v in Bᶜ, g v ^ p ∂μ :=
    (integral_add_compl hm hgp_int).symm
  -- On Bᶜ: g v ≤ δ, so g v ^ p ≤ δ ^ p
  have hsmall : (∫ v in Bᶜ, g v ^ p ∂μ) ≤ δ ^ p * μ.real univ := by
    have hfin : μ Bᶜ ≠ ⊤ := measure_ne_top μ Bᶜ
    have h1 : (∫ v in Bᶜ, g v ^ p ∂μ) ≤ ∫ _v in Bᶜ, δ ^ p ∂μ :=
      setIntegral_mono_on hgp_int.integrableOn (integrableOn_const hfin) hm.compl fun v hv =>
        Real.rpow_le_rpow (hg_nn v) (not_lt.mp hv) hp0.le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    have hμle : μ.real Bᶜ ≤ μ.real univ :=
      ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (Set.subset_univ _))
    exact h1.trans (mul_le_mul_of_nonneg_left hμle (Real.rpow_nonneg hδ.le p))
  -- On B: g v ^ p ≤ ε * g v + ε^(-p / (1 - p))
  have hbig : (∫ v in B, g v ^ p ∂μ) ≤
      ε * (∫ v, g v ∂μ) + ε ^ (-p / (1 - p)) * μ.real B := by
    have hfin : μ B ≠ ⊤ := measure_ne_top μ B
    have hrhs_int : IntegrableOn (fun v => ε * g v + ε ^ (-p / (1 - p))) B μ :=
      (hg_int.integrableOn.const_mul ε).add (integrableOn_const hfin)
    have h1 : (∫ v in B, g v ^ p ∂μ) ≤ ∫ v in B, (ε * g v + ε ^ (-p / (1 - p))) ∂μ :=
      setIntegral_mono_on hgp_int.integrableOn hrhs_int hm fun v _ =>
        Compactness.young_sublinear_bound (hg_nn v) hε hp0 hp1
    rw [integral_add (hg_int.integrableOn.const_mul ε) (integrableOn_const hfin),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real B)] at h1
    have h2 : (∫ v in B, g v ∂μ) ≤ ∫ v, g v ∂μ :=
      setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
    have h3 := mul_le_mul_of_nonneg_left h2 hε.le
    linarith
  linarith

/-- Non-vacuous witness: `κ = 2`, `M_int = 1`, `K_int = 2`, `L2_int = 1` satisfies
`wu_peng_to_factor` sharply (`1 ≤ (1 - 1/2) * 2 = 1`). -/
theorem witness_wu_peng_kappa2 : (1 : ℝ) ≤ Round.factor 2 * 2 :=
  wu_peng_to_factor (κ := 2) (M_int := 1) (K_int := 2) (L2_int := 1)
    (by norm_num) (by norm_num) (by norm_num)

end WeakRoundFull
end MarkedFibres
