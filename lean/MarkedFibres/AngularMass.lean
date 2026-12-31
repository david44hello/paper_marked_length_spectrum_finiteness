-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Angular mass concentration and unweighted slope interpolation (Theorem `angularmass`)

Proves the analytic core of Section 18:
1. Pointwise singular-value control `|B| ≤ |C| ≤ s₀^{-(d-1)} J` from a uniform lower bound
   `s₀ > 0` on all singular values of `C` and `|T| ≤ 1`.
2. Lower mass bound on `{|T| ≥ c}`: from `∫ |B| ≥ c₀ > 0`, `|B| ≤ |T| |C|`, and `∫ |C| ≤ K`,
   choosing `c = min (c₀ / 2) (c₀ / (2 K))` yields `∫_{|T| ≥ c} |B| ≥ c`.
3. Unweighted slope interpolation for every `q > 1`:
   `(∫ |T|^2)^(q - 1) * (∫ |C|^q) ≥ c^(3 q - 2) > 0`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace AngularMass

open Filter Set Real MeasureTheory Finset
open scoped Topology

/-- Pointwise largest-singular-value control by the determinant:
if `σ : Fin d → ℝ` satisfies `0 < s0 ≤ σ i` for all `i`, then for every `i`,
`σ i ≤ s0⁻¹ ^ (d - 1) * ∏ j, σ j`. -/
theorem singular_le_det_of_lower {d : ℕ} {σ : Fin d → ℝ} {s0 : ℝ}
    (hs0 : 0 < s0) (hlo : ∀ j, s0 ≤ σ j) (i : Fin d) :
    σ i ≤ s0⁻¹ ^ (d - 1) * ∏ j : Fin d, σ j := by
  have hprod : (∏ j : Fin d, σ j) = σ i * ∏ j ∈ Finset.univ.erase i, σ j :=
    (Finset.mul_prod_erase Finset.univ σ (Finset.mem_univ i)).symm
  have hcard : (Finset.univ.erase i).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hrest : s0 ^ (d - 1) ≤ ∏ j ∈ Finset.univ.erase i, σ j := by
    have hgen : ∀ S : Finset (Fin d), s0 ^ S.card ≤ ∏ j ∈ S, σ j := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_le_mul (hlo a) ih (pow_nonneg hs0.le _) (hs0.le.trans (hlo a))
    rw [← hcard]
    exact hgen (Finset.univ.erase i)
  have hσi : 0 ≤ σ i := hs0.le.trans (hlo i)
  have hmul := mul_le_mul_of_nonneg_left hrest hσi
  rw [← hprod] at hmul
  have hinv := mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr hs0.le) (d - 1))
  have hcancel : s0⁻¹ ^ (d - 1) * (σ i * s0 ^ (d - 1)) = σ i := by
    rw [inv_pow]; field_simp
  linarith

/-- Splitting `{|T| ≥ c}` vs `{|T| < c}` from `∫ |B| ≥ c₀`, `|B| ≤ |T| |C|`, and `∫ |C| ≤ K`:
taking `c ≤ min (c₀ / 2) (c₀ / (2 K))` yields `∫_{|T| ≥ c} |B| ≥ c`. -/
theorem large_slope_mass_lower {S : Type} [MeasurableSpace S] {μ : Measure S}
    {B C T : S → ℝ} {c0 K : ℝ} (_hc0 : 0 < c0) (hK : 0 < K)
    (_hB_nn : ∀ v, 0 ≤ B v) (hC_nn : ∀ v, 0 ≤ C v) (_hT_nn : ∀ v, 0 ≤ T v)
    (hBTC : ∀ v, B v ≤ T v * C v)
    (hB_int : Integrable B μ) (hC_int : Integrable C μ)
    (hB_lo : c0 ≤ ∫ v, B v ∂μ) (hC_hi : (∫ v, C v ∂μ) ≤ K)
    (c : ℝ) (hc_pos : 0 < c) (hc_le1 : c ≤ c0 / 2) (hc_le2 : c ≤ c0 / (2 * K))
    (hm : MeasurableSet {v : S | c ≤ T v}) :
    c ≤ ∫ v in {v : S | c ≤ T v}, B v ∂μ := by
  set A := {v : S | c ≤ T v}
  have hsplit : (∫ v, B v ∂μ) = (∫ v in A, B v ∂μ) + ∫ v in Aᶜ, B v ∂μ :=
    (integral_add_compl hm hB_int).symm
  have hsmall : (∫ v in Aᶜ, B v ∂μ) ≤ c * K := by
    have hpt : Set.indicator Aᶜ B ≤ fun v => c * C v := by
      intro v
      by_cases hv : v ∈ Aᶜ
      · rw [Set.indicator_of_mem hv]
        have hlt : T v < c := by simpa [A] using hv
        exact (hBTC v).trans (mul_le_mul_of_nonneg_right hlt.le (hC_nn v))
      · rw [Set.indicator_of_notMem hv]
        exact mul_nonneg hc_pos.le (hC_nn v)
    have h1 := integral_mono (hB_int.indicator hm.compl) (hC_int.const_mul c) hpt
    rw [integral_indicator hm.compl, integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hC_hi hc_pos.le)
  have hcK : c * K ≤ c0 / 2 := by
    have := mul_le_mul_of_nonneg_right hc_le2 hK.le
    have hsimp : c0 / (2 * K) * K = c0 / 2 := by field_simp
    linarith
  linarith

/-- Unweighted slope interpolation of Theorem `angularmass` for every `q > 1`:
from `∫_{|T| ≥ c} |C| ≥ c`, Markov `μ.real {|T| ≥ c} ≤ c⁻² ∫ |T|²`, and Young's inequality,
`(∫ |T|²)^(q - 1) * (∫ |C|^q) ≥ c^(3 q - 2)`. -/
theorem unweighted_slope_interpolation {S : Type} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {C T : S → ℝ} {c q : ℝ}
    (hc : 0 < c) (hq : 1 < q)
    (hC_nn : ∀ v, 0 ≤ C v) (_hT_nn : ∀ v, 0 ≤ T v)
    (hT2_int : Integrable (fun v => T v ^ 2) μ)
    (hCq_int : Integrable (fun v => C v ^ q) μ)
    (hC_int : Integrable C μ)
    (hm : MeasurableSet {v : S | c ≤ T v})
    (hlow : c ≤ ∫ v in {v : S | c ≤ T v}, C v ∂μ) :
    c ^ (3 * q - 2) ≤ (∫ v, T v ^ 2 ∂μ) ^ (q - 1) * (∫ v, C v ^ q ∂μ) := by
  set A := {v : S | c ≤ T v}
  set p := q / (q - 1)
  have hq1 : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := div_pos hq_pos hq1
  have hconj : Real.HolderConjugate q p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    unfold p
    field_simp
    ring
  have hμA_nn : 0 ≤ μ.real A := ENNReal.toReal_nonneg
  have hCq_nn : 0 ≤ ∫ v, C v ^ q ∂μ := integral_nonneg fun v => Real.rpow_nonneg (hC_nn v) q
  -- Step 1: Markov: c^2 * μ.real A ≤ ∫ T^2
  have hmarkov : c ^ 2 * μ.real A ≤ ∫ v, T v ^ 2 ∂μ := by
    have hfin : μ A ≠ ⊤ := measure_ne_top μ A
    have h1 : c ^ 2 * μ.real A ≤ ∫ v in A, T v ^ 2 ∂μ := by
      have := setIntegral_mono_on (integrableOn_const hfin) hT2_int.integrableOn hm
        (fun v (hv : c ≤ T v) => pow_le_pow_left₀ hc.le hv 2)
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using this
    exact h1.trans (setIntegral_le_integral hT2_int (Eventually.of_forall fun v => sq_nonneg _))
  -- Step 2: Direct Young-inequality Hölder: for every t > 0,
  -- ∫_A C ≤ (t^q / q) * ∫ C^q + (t^(-p) / p) * μ.real A
  have hyoung_all : ∀ t : ℝ, 0 < t →
      (∫ v in A, C v ∂μ) ≤ (t ^ q / q) * (∫ v, C v ^ q ∂μ) + (t ^ (-p) / p) * μ.real A := by
    intro t ht
    have hpt : ∀ v ∈ A, C v ≤ (t ^ q / q) * C v ^ q + t ^ (-p) / p := by
      intro v _
      have hy := Real.young_inequality_of_nonneg (mul_nonneg ht.le (hC_nn v))
        (inv_nonneg.mpr ht.le) hconj
      have hL : (t * C v) * t⁻¹ = C v := by field_simp
      have hR1 : (t * C v) ^ q / q = (t ^ q / q) * C v ^ q := by
        rw [Real.mul_rpow ht.le (hC_nn v)]; ring
      have hR2 : (t⁻¹) ^ p / p = t ^ (-p) / p := by
        rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
      rw [hL, hR1, hR2] at hy
      exact hy
    have hfin : μ A ≠ ⊤ := measure_ne_top μ A
    have hrhs_int : IntegrableOn (fun v => (t ^ q / q) * C v ^ q + t ^ (-p) / p) A μ :=
      (hCq_int.integrableOn.const_mul _).add (integrableOn_const hfin)
    have h1 := setIntegral_mono_on hC_int.integrableOn hrhs_int hm hpt
    rw [integral_add (hCq_int.integrableOn.const_mul _) (integrableOn_const hfin),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real A)] at h1
    have h2 : (∫ v in A, C v ^ q ∂μ) ≤ ∫ v, C v ^ q ∂μ :=
      setIntegral_le_integral hCq_int (Eventually.of_forall fun v => Real.rpow_nonneg (hC_nn v) q)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t ^ q / q by positivity)
    linarith
  -- Step 3: Show both μ.real A > 0 and ∫ C^q > 0, then plug in optimal t
  have hμA_pos : 0 < μ.real A := by
    by_contra hle
    have h0 : μ.real A = 0 := le_antisymm (not_lt.mp hle) hμA_nn
    have hμ0 : μ A = 0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ A)
    have hint0 : (∫ v in A, C v ∂μ) = 0 := by rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
    linarith
  have hCq_pos : 0 < ∫ v, C v ^ q ∂μ := by
    by_contra hle
    have h0 : (∫ v, C v ^ q ∂μ) = 0 := le_antisymm (not_lt.mp hle) hCq_nn
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun v => Real.rpow_nonneg (hC_nn v) q) hCq_int).mp h0
    have hC0 : ∀ᵐ v ∂μ, C v = 0 := hae.mono fun v hv => by
      have hv' : C v ^ q = 0 := hv
      by_contra hne
      have : 0 < C v ^ q := Real.rpow_pos_of_pos (lt_of_le_of_ne (hC_nn v) (Ne.symm hne)) q
      linarith
    have hint0 : (∫ v in A, C v ∂μ) = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae hC0)
    linarith
  set I := ∫ v, C v ^ q ∂μ
  set t := (μ.real A / I) ^ (1 / (q + p))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hμA_pos hCq_pos) _
  have hqp : q + p = q * p := by unfold p; field_simp; ring
  have h1q : q / (q + p) = 1 / p := by rw [hqp]; field_simp
  have h1p : p / (q + p) = 1 / q := by rw [hqp]; field_simp
  have htq : t ^ q * I = I ^ (1 / q) * (μ.real A) ^ (1 / p) := by
    unfold t
    rw [← Real.rpow_mul (div_nonneg hμA_pos.le hCq_pos.le), one_div_mul_eq_div, h1q,
      Real.div_rpow hμA_pos.le hCq_pos.le]
    have hI_split : I / I ^ (1 / p) = I ^ (1 / q) := by
      calc I / I ^ (1 / p) = I ^ (1 : ℝ) / I ^ (1 / p) := by rw [Real.rpow_one]
        _ = I ^ ((1 : ℝ) - 1 / p) := (Real.rpow_sub hCq_pos _ _).symm
        _ = I ^ (1 / q) := by
            congr 1
            have := hconj.inv_add_inv_eq_one
            simp only [one_div]
            linarith
    calc (μ.real A) ^ (1 / p) / I ^ (1 / p) * I = (μ.real A) ^ (1 / p) * (I / I ^ (1 / p)) := by ring
      _ = (μ.real A) ^ (1 / p) * I ^ (1 / q) := by rw [hI_split]
      _ = I ^ (1 / q) * (μ.real A) ^ (1 / p) := by ring
  have htp : t ^ (-p) * μ.real A = I ^ (1 / q) * (μ.real A) ^ (1 / p) := by
    unfold t
    rw [← Real.rpow_mul (div_nonneg hμA_pos.le hCq_pos.le),
      show 1 / (q + p) * -p = -(p / (q + p)) by ring, h1p,
      Real.rpow_neg (div_nonneg hμA_pos.le hCq_pos.le), Real.div_rpow hμA_pos.le hCq_pos.le,
      inv_div]
    have hA_split : μ.real A / (μ.real A) ^ (1 / q) = (μ.real A) ^ (1 / p) := by
      calc μ.real A / (μ.real A) ^ (1 / q) = (μ.real A) ^ (1 : ℝ) / (μ.real A) ^ (1 / q) := by
            rw [Real.rpow_one]
        _ = (μ.real A) ^ ((1 : ℝ) - 1 / q) := (Real.rpow_sub hμA_pos _ _).symm
        _ = (μ.real A) ^ (1 / p) := by
            congr 1
            have := hconj.inv_add_inv_eq_one
            simp only [one_div]
            linarith
    calc I ^ (1 / q) / (μ.real A) ^ (1 / q) * μ.real A
        = I ^ (1 / q) * (μ.real A / (μ.real A) ^ (1 / q)) := by ring
      _ = I ^ (1 / q) * (μ.real A) ^ (1 / p) := by rw [hA_split]
  have hholder : (∫ v in A, C v ∂μ) ≤ I ^ (1 / q) * (μ.real A) ^ (1 / p) := by
    have hy := hyoung_all t ht_pos
    have hrew1 : t ^ q / q * I = (1 / q) * (t ^ q * I) := by ring
    have hrew2 : t ^ (-p) / p * μ.real A = (1 / p) * (t ^ (-p) * μ.real A) := by ring
    rw [hrew1, hrew2, htq, htp, ← add_mul] at hy
    have hsum1 : 1 / q + 1 / p = 1 := by
      have := hconj.inv_add_inv_eq_one
      simpa [one_div] using this
    rwa [hsum1, one_mul] at hy
  -- Step 4: Raise c ≤ I^(1/q) * (μ.real A)^(1/p) to the q-th power and apply Markov
  have hcomb : c ≤ I ^ (1 / q) * (μ.real A) ^ (1 / p) := hlow.trans hholder
  have hpow := Real.rpow_le_rpow hc.le hcomb hq_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hCq_nn _) (Real.rpow_nonneg hμA_nn _),
    ← Real.rpow_mul hCq_nn, ← Real.rpow_mul hμA_nn] at hpow
  have h1q' : 1 / q * q = 1 := by field_simp
  have h1p' : 1 / p * q = q - 1 := by unfold p; field_simp
  rw [h1q', h1p', Real.rpow_one] at hpow
  have hmarkov_pow : (c ^ 2) ^ (q - 1) * (μ.real A) ^ (q - 1) ≤ (∫ v, T v ^ 2 ∂μ) ^ (q - 1) := by
    rw [← Real.mul_rpow (sq_nonneg c) hμA_nn]
    exact Real.rpow_le_rpow (by positivity) hmarkov hq1.le
  have hlhs_pow : (c ^ 2) ^ (q - 1) * c ^ q = c ^ (3 * q - 2) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
    congr 1; push_cast; ring
  calc c ^ (3 * q - 2)
      = (c ^ 2) ^ (q - 1) * c ^ q := hlhs_pow.symm
    _ ≤ (c ^ 2) ^ (q - 1) * (I * (μ.real A) ^ (q - 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((c ^ 2) ^ (q - 1) * (μ.real A) ^ (q - 1)) * I := by ring
    _ ≤ (∫ v, T v ^ 2 ∂μ) ^ (q - 1) * I :=
        mul_le_mul_of_nonneg_right hmarkov_pow hCq_nn

/-- Non-vacuous witness: `d = 3`, `s0 = 1/2`, `σ = (1, 1, 1)` gives `1 ≤ 4 * 1`. -/
theorem witness_singular_d3 :
    (1 : ℝ) ≤ ((1 / 2 : ℝ)⁻¹) ^ (3 - 1) * ∏ _j : Fin 3, (1 : ℝ) :=
  singular_le_det_of_lower (d := 3) (σ := fun _ => 1) (s0 := 1 / 2)
    (by norm_num) (fun _ => by norm_num) 0

end AngularMass
end MarkedFibres
