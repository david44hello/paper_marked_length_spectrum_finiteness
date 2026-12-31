-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Remainder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Large angular derivatives and the exceptional set (Lemma `largeC` and (eq:weakerror)–(eq:weakbad))

Proves the analytic core of Section 12:
1. Tail estimate `∫_{J ≥ 2} J dμ ≤ 8 D` from `∫ log J dμ ≥ 0` and `D = ∫ (J - 1) dμ`.
2. Pointwise convexity + Markov survival bound along `[-1, 1]`:
   if `f : ℝ → ℝ` is convex with `f(0) = M ≥ 0` and `g : ℝ → ℝ` satisfies
   `∫_{-1}^1 g(s) ds ≤ 2 d`, then the subset of `[-1, 1]` where `f(s) ≥ M` and
   `g(s) ≤ 4 d` has measure at least `1/2`.
3. Flow-invariant integration yielding `∫_{M ≥ 2/c} M dμ ≤ (4/c) ∫_{J ≥ 2} J dμ ≤ (32/c) D`,
   and extension to any fixed threshold `1 + η` (`η > 0`).
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace LargeC

open Filter Set Real MeasureTheory
open scoped Topology ENNReal

/-- Elementary entropy bound for large `x ≥ 2`: `x ≤ 8 (x - 1 - log x)`. -/
theorem large_le_eight_entropy {x : ℝ} (hx : 2 ≤ x) :
    x ≤ 8 * entropy x := by
  unfold entropy
  have hlog2 : Real.log 2 ≤ 3 / 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have hlog_div : Real.log (x / 2) ≤ x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hlogx : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    ring_nf
  linarith

/-- Tail bound for `J ≥ 2`: if `0 < J` a.e., `∫ log J ≥ 0`, and `D = ∫ (J - 1)`,
then `∫_{J ≥ 2} J ≤ 8 D`. -/
theorem integral_large_J {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {J : V → ℝ}
    (hJpos : ∀ᵐ v ∂μ, 0 < J v)
    (hJint : Integrable J μ) (hlogint : Integrable (fun v => Real.log (J v)) μ)
    (hlog_nonneg : 0 ≤ ∫ v, Real.log (J v) ∂μ)
    (hm : MeasurableSet {v : V | 2 ≤ J v}) :
    (∫ v in {v : V | 2 ≤ J v}, J v ∂μ) ≤ 8 * ∫ v, (J v - 1) ∂μ := by
  have hpt : Set.indicator {v : V | 2 ≤ J v} J ≤ᵐ[μ] fun v => 8 * entropy (J v) := by
    filter_upwards [hJpos] with v hv
    by_cases h2 : 2 ≤ J v
    · rw [Set.indicator_of_mem (show v ∈ {v : V | 2 ≤ J v} from h2)]
      exact large_le_eight_entropy h2
    · rw [Set.indicator_of_notMem (show v ∉ {v : V | 2 ≤ J v} from h2)]
      exact mul_nonneg (by norm_num) (entropy_nonneg hv)
  have hJ1 : Integrable (fun v => J v - 1) μ := hJint.sub (integrable_const 1)
  have hent_int : Integrable (fun v => entropy (J v)) μ := by
    unfold entropy
    exact hJ1.sub hlogint
  have h1 := integral_mono_ae (hJint.indicator hm) (hent_int.const_mul 8) hpt
  rw [integral_indicator hm, integral_const_mul] at h1
  have hent_le : (∫ v, entropy (J v) ∂μ) ≤ ∫ v, (J v - 1) ∂μ := by
    have heq : (∫ v, entropy (J v) ∂μ) = (∫ v, (J v - 1) ∂μ) - ∫ v, Real.log (J v) ∂μ := by
      unfold entropy
      exact integral_sub hJ1 hlogint
    linarith
  linarith

/-- Convex half-interval lemma: if `f : ℝ → ℝ` is convex on `Icc (-1) 1`,
then either `∀ s ∈ Icc 0 1, f 0 ≤ f s` or `∀ s ∈ Icc (-1) 0, f 0 ≤ f s`. -/
theorem convex_half_interval {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Icc (-1) 1) f) :
    (∀ s ∈ Icc (0 : ℝ) 1, f 0 ≤ f s) ∨ (∀ s ∈ Icc (-1 : ℝ) 0, f 0 ≤ f s) := by
  by_contra h
  push Not at h
  obtain ⟨⟨s, hs, hfs⟩, ⟨t, ht, hft⟩⟩ := h
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (fun he => by subst he; exact lt_irrefl _ hfs)
  have ht_neg : t < 0 := lt_of_le_of_ne ht.2 (fun he => by subst he; exact lt_irrefl _ hft)
  have hden : 0 < s - t := by linarith
  set a := -t / (s - t)
  set b := s / (s - t)
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have hb : 0 ≤ b := div_nonneg hs_pos.le hden.le
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have hcomb : a * s + b * t = 0 := by unfold a b; field_simp; ring
  have hmem_s : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hmem_t : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hcv := hconv.2 hmem_s hmem_t ha hb hab
  simp only [smul_eq_mul] at hcv
  rw [hcomb] at hcv
  have ha_pos : 0 < a := div_pos (by linarith) hden
  have hb_pos : 0 < b := div_pos hs_pos hden
  have h1 : a * f s < a * f 0 := mul_lt_mul_of_pos_left hfs ha_pos
  have h2 : b * f t < b * f 0 := mul_lt_mul_of_pos_left hft hb_pos
  have h3 : a * f 0 + b * f 0 = f 0 := by linear_combination f 0 * hab
  linarith

/-- Markov survival lemma on `Icc (-1) 1`: if `f` is convex on `Icc (-1) 1` with `f 0 = M`,
`g ≥ 0` is integrable on `Icc (-1) 1` with `∫_{Icc (-1) 1} g ≤ 2 d`, and `d > 0`,
then the good set `{s ∈ Icc (-1) 1 | M ≤ f s ∧ g s ≤ 4 d}` has Lebesgue measure ≥ `1/2`. -/
theorem good_set_measure_ge_half {f g : ℝ → ℝ} {M d : ℝ} (hd : 0 < d)
    (hconv : ConvexOn ℝ (Icc (-1) 1) f) (hf0 : f 0 = M)
    (hg_nonneg : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ g s)
    (hg_int : IntegrableOn g (Icc (-1) 1) volume)
    (hg_bound : (∫ s in Icc (-1 : ℝ) 1, g s) ≤ 2 * d)
    (hm_bad : MeasurableSet {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ 4 * d < g s}) :
    (1 / 2 : ℝ≥0∞) ≤ volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ M ≤ f s ∧ g s ≤ 4 * d} := by
  set bad := {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ 4 * d < g s}
  have hbad_sub : bad ⊆ Icc (-1 : ℝ) 1 := fun s hs => hs.1
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one]; norm_num
  have hmarkov : volume bad ≤ (1 / 2 : ℝ≥0∞) := by
    have hbad_fin : volume bad < ⊤ :=
      lt_of_le_of_lt (measure_mono hbad_sub) (by simp [Real.volume_Icc])
    have h1 : (4 * d) * volume.real bad ≤ ∫ s in bad, g s := by
      have := setIntegral_mono_on (integrableOn_const hbad_fin.ne)
        (hg_int.mono_set hbad_sub) hm_bad (fun s hs => hs.2.le)
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using this
    have h2 : (∫ s in bad, g s) ≤ ∫ s in Icc (-1 : ℝ) 1, g s :=
      setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Icc hg_nonneg)
        (Eventually.of_forall hbad_sub)
    have hreal : volume.real bad ≤ 1 / 2 := by nlinarith
    have hne : volume bad ≠ ⊤ := hbad_fin.ne
    rw [Measure.real] at hreal
    have hle := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal hne] at hle
    exact hle.trans_eq h12.symm
  have hhalf : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [h12, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rcases convex_half_interval hconv with hR | hL
  · set H := Icc (0 : ℝ) 1
    have hH_sub : H \ bad ⊆ {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ M ≤ f s ∧ g s ≤ 4 * d} := by
      rintro s ⟨hsH, hsnb⟩
      have hsI : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hsH.1], hsH.2⟩
      refine ⟨hsI, hf0 ▸ hR s hsH, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hsnb ⟨hsI, hgt⟩
    have hvolH : volume H = 1 := by simp [H, Real.volume_Icc]
    have hdiff : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ≤ volume (H \ bad) := by
      calc (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ≤ volume H - volume bad := by
            rw [hvolH]; exact tsub_le_tsub_left hmarkov 1
        _ ≤ volume (H \ bad) := le_measure_sdiff
    rw [hhalf] at hdiff
    exact hdiff.trans (measure_mono hH_sub)
  · set H := Icc (-1 : ℝ) 0
    have hH_sub : H \ bad ⊆ {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ M ≤ f s ∧ g s ≤ 4 * d} := by
      rintro s ⟨hsH, hsnb⟩
      have hsI : s ∈ Icc (-1 : ℝ) 1 := ⟨hsH.1, by linarith [hsH.2]⟩
      refine ⟨hsI, hf0 ▸ hL s hsH, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hsnb ⟨hsI, hgt⟩
    have hvolH : volume H = 1 := by simp [H, Real.volume_Icc]
    have hdiff : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ≤ volume (H \ bad) := by
      calc (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ≤ volume H - volume bad := by
            rw [hvolH]; exact tsub_le_tsub_left hmarkov 1
        _ ≤ volume (H \ bad) := le_measure_sdiff
    rw [hhalf] at hdiff
    exact hdiff.trans (measure_mono hH_sub)

/-- Final integration step of Lemma `largeC`:
if on `{M ≥ 2/c}` we have `∫_{M ≥ 2/c} M dμ ≤ (4/c) ∫_{J ≥ 2} J dμ`,
then `∫_{M ≥ 2/c} M dμ ≤ (32/c) D`. -/
theorem largeC_integral_bound {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {M J : V → ℝ} {c : ℝ} (hc : 0 < c)
    (hJpos : ∀ᵐ v ∂μ, 0 < J v)
    (hJint : Integrable J μ) (hlogint : Integrable (fun v => Real.log (J v)) μ)
    (hlog_nonneg : 0 ≤ ∫ v, Real.log (J v) ∂μ)
    (hmJ : MeasurableSet {v : V | 2 ≤ J v})
    (havg : (∫ v in {v : V | 2 / c ≤ M v}, M v ∂μ) ≤
      (4 / c) * ∫ v in {v : V | 2 ≤ J v}, J v ∂μ) :
    (∫ v in {v : V | 2 / c ≤ M v}, M v ∂μ) ≤ (32 / c) * ∫ v, (J v - 1) ∂μ := by
  have h1 := integral_large_J hJpos hJint hlogint hlog_nonneg hmJ
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / c)
  have hrew : (4 / c) * (8 * ∫ v, (J v - 1) ∂μ) = (32 / c) * ∫ v, (J v - 1) ∂μ := by ring
  linarith

/-- Extending Lemma `largeC` down to any fixed threshold `1 + η` (`η > 0`):
on `{1 + η ≤ M ≤ R₀}`, `(M⁻¹ - 1)^2 ≥ (η / (1 + η))^2`, so Markov controls the
intermediate range by `O_η(D)`. -/
theorem intermediate_range_bound {V : Type} [MeasurableSpace V] {μ : Measure V}
    {M E : V → ℝ} {η R0 D : ℝ} (hη : 0 < η) (hR0 : 0 ≤ R0)
    (hE_nonneg : ∀ᵐ v ∂μ, 0 ≤ E v) (hE_int : Integrable E μ)
    (hE_bound : (∫ v, E v ∂μ) ≤ D)
    (hlower : ∀ᵐ v ∂μ, 1 + η ≤ M v → (η / (1 + η)) ^ 2 ≤ E v)
    (hMint : IntegrableOn M {v : V | 1 + η ≤ M v ∧ M v ≤ R0} μ)
    (hm : MeasurableSet {v : V | 1 + η ≤ M v ∧ M v ≤ R0}) :
    (∫ v in {v : V | 1 + η ≤ M v ∧ M v ≤ R0}, M v ∂μ) ≤
      R0 * ((1 + η) / η) ^ 2 * D := by
  have hpt : Set.indicator {v : V | 1 + η ≤ M v ∧ M v ≤ R0} M ≤ᵐ[μ]
      fun v => R0 * ((1 + η) / η) ^ 2 * E v := by
    filter_upwards [hE_nonneg, hlower] with v hEv hlv
    by_cases hmem : 1 + η ≤ M v ∧ M v ≤ R0
    · rw [Set.indicator_of_mem (show v ∈ {v : V | 1 + η ≤ M v ∧ M v ≤ R0} from hmem)]
      have h1 := hlv hmem.1
      have hinv : 1 ≤ ((1 + η) / η) ^ 2 * E v := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((1 + η) / η) ^ 2)
        have hcancel : ((1 + η) / η) ^ 2 * (η / (1 + η)) ^ 2 = 1 := by field_simp
        linarith
      nlinarith
    · rw [Set.indicator_of_notMem (show v ∉ {v : V | 1 + η ≤ M v ∧ M v ≤ R0} from hmem)]
      positivity
  have h1 := integral_mono_ae ((integrable_indicator_iff hm).mpr hMint)
    (hE_int.const_mul (R0 * ((1 + η) / η) ^ 2)) hpt
  rw [integral_indicator hm, integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hE_bound (by positivity))

/-- Non-vacuous witness: `x = 2` satisfies `2 ≤ 8 * entropy 2`. -/
theorem witness_entropy_two : (2 : ℝ) ≤ 8 * entropy 2 :=
  large_le_eight_entropy le_rfl

end LargeC
end MarkedFibres
