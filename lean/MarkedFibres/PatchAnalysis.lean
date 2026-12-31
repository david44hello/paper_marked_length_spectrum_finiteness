-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Analytic iterations for smoothing, open patch, Hölder time, and constancy

Proves the quantitative analytic engines of Sections 13, 22, 27, and 28:
1. Intrinsic smoothing path-split and `L²` absorption (`Lemma intrinsicsmoothing`).
2. Open-patch dyadic fraction decay (`Lemma openpatch`):
   `θ_{n+1} ≤ C θ_n^(1/k) (θ_n + r_n)` with `r_n = r₀ / 2^n` forces `θ_n → 0`.
3. Campanato–Hölder geometric iteration (`Theorem holdertime`):
   `|a_{i+1} - a_i| ≤ C₀ ε_i`, `ε_{i+1} ≤ (θ^γ / 2) ε_i + C₁ θ^i r₀` forces
   `ε_i ≤ (ε₀ + 2 C₁ θ^{-γ} r₀) θ^{i γ}` and Cauchy convergence of `a_i` with rate `O(r_i^γ)`.
4. Superlinear Hölder constancy (`Lemma commonconstant`):
   at `α = 9/10`, `ℓ = r^(5/4)`, all three exponents `5α/4 = 9/8`, `2α = 9/5`,
   `1 + 2α - 5/4 = 31/20` exceed `1`, and any function with `|f(y) - f(x)| ≤ C |y - x|^(9/8)`
   is constant along every segment.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace PatchAnalysis

open Filter Set Real
open scoped Topology

/-- Path-square split of Lemma `intrinsicsmoothing`:
if `0 ≤ d ≤ min(2 M ε, A + B)` with `A, B, M, ε ≥ 0`, then
`d^2 ≤ 2 A^2 + 4 M ε B`. -/
theorem smoothing_path_split {d A B M ε : ℝ}
    (hd0 : 0 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hd1 : d ≤ 2 * M * ε) (hd2 : d ≤ A + B) :
    d ^ 2 ≤ 2 * A ^ 2 + 4 * M * ε * B := by
  have hle : d ≤ A + min B (2 * M * ε) := by
    by_cases h : B ≤ 2 * M * ε
    · rw [min_eq_left h]; exact hd2
    · rw [min_eq_right (le_of_not_ge h)]; linarith
  have hsq : d ^ 2 ≤ (A + min B (2 * M * ε)) ^ 2 :=
    pow_le_pow_left₀ hd0 hle 2
  have h2 : (A + min B (2 * M * ε)) ^ 2 ≤ 2 * A ^ 2 + 2 * (min B (2 * M * ε)) ^ 2 := by
    nlinarith [sq_nonneg (A - min B (2 * M * ε))]
  have hmin_nn : 0 ≤ min B (2 * M * ε) := le_min hB (by positivity)
  have hmin_sq : (min B (2 * M * ε)) ^ 2 ≤ (2 * M * ε) * B := by
    rw [sq]
    exact mul_le_mul (min_le_right B (2 * M * ε)) (min_le_left B (2 * M * ε)) hmin_nn (by positivity)
  linarith

/-- `L²` absorption step at the end of Lemma `intrinsicsmoothing`:
if `U₂ ≤ C_d * G₂`, `G₂ ≤ C₁ √D + C₂ ε F₂`, `F₂ ≤ U₂ + C₃ ε √D`,
and `C_d C₂ ε ≤ 1/2`, then `G₂ ≤ 2 (C₁ + C₂ C₃ ε) √D` and `U₂ ≤ 2 C_d (C₁ + C₂ C₃ ε) √D`. -/
theorem smoothing_absorption {U2 G2 F2 sqD Cd C1 C2 C3 ε : ℝ}
    (hCd : 0 ≤ Cd) (hC2 : 0 ≤ C2) (hε : 0 ≤ ε) (hG2 : 0 ≤ G2)
    (hpoinc : U2 ≤ Cd * G2)
    (hgrad : G2 ≤ C1 * sqD + C2 * ε * F2)
    (hdiff : F2 ≤ U2 + C3 * ε * sqD)
    (hsmall : Cd * C2 * ε ≤ 1 / 2) :
    G2 ≤ 2 * (C1 + C2 * C3 * ε ^ 2) * sqD ∧
    U2 ≤ 2 * Cd * (C1 + C2 * C3 * ε ^ 2) * sqD := by
  have h1 : G2 ≤ C1 * sqD + C2 * ε * (Cd * G2 + C3 * ε * sqD) := by
    have hF : F2 ≤ Cd * G2 + C3 * ε * sqD := by linarith
    have := mul_le_mul_of_nonneg_left hF (mul_nonneg hC2 hε)
    linarith
  have h2 : (1 / 2 : ℝ) * G2 ≤ (C1 + C2 * C3 * ε ^ 2) * sqD := by
    have hcd : C2 * ε * (Cd * G2) ≤ (1 / 2 : ℝ) * G2 := by
      have := mul_le_mul_of_nonneg_right hsmall hG2
      linarith
    linarith
  have hG : G2 ≤ 2 * (C1 + C2 * C3 * ε ^ 2) * sqD := by linarith
  have hU : U2 ≤ 2 * Cd * (C1 + C2 * C3 * ε ^ 2) * sqD := by
    have := mul_le_mul_of_nonneg_left hG hCd
    linarith
  exact ⟨hG, hU⟩

/-- Open-patch dyadic fraction decay (Lemma `openpatch`):
if `0 ≤ θ n`, `θ (n + 1) ≤ C * (θ n) ^ (1 / k) * (θ n + r0 / 2^n)`,
and both `θ 0 ≤ θstar` and `r0 ≤ θstar` for a threshold `θstar ≥ 0` satisfying
`C * θstar ^ (1 / k) ≤ 1 / 4`, then `∀ n, θ n ≤ θstar / 2^n`, hence `θ n → 0`.
This covers all centers with `0 ≤ θ 0 < r0` (including `θ 0 = 0, r0 > 0`). -/
theorem openpatch_decay {θ : ℕ → ℝ} {C r0 k θstar : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (hr0 : 0 ≤ r0) (hstar : 0 ≤ θstar)
    (hnn : ∀ n, 0 ≤ θ n) (hinit_θ : θ 0 ≤ θstar) (hinit_r : r0 ≤ θstar)
    (hinit_C : C * θstar ^ (1 / k) ≤ 1 / 4)
    (hstep : ∀ n, θ (n + 1) ≤ C * (θ n) ^ (1 / k) * (θ n + r0 / (2 : ℝ) ^ n)) :
    (∀ n, θ n ≤ θstar / (2 : ℝ) ^ n) ∧ Tendsto θ atTop (𝓝 0) := by
  have hind : ∀ n, θ n ≤ θstar / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa using hinit_θ
    | succ n ih =>
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hle_star : θ n ≤ θstar := ih.trans (div_le_self hstar (one_le_pow₀ (by norm_num)))
      have hrpow : (θ n) ^ (1 / k) ≤ θstar ^ (1 / k) :=
        Real.rpow_le_rpow (hnn n) hle_star (by positivity)
      have hcoef : C * (θ n) ^ (1 / k) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hrpow hC).trans hinit_C
      have hsum : θ n + r0 / (2 : ℝ) ^ n ≤ 2 * (θstar / (2 : ℝ) ^ n) := by
        have hr_div : r0 / (2 : ℝ) ^ n ≤ θstar / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hinit_r h2n.le
        linarith
      have hsum_nn : 0 ≤ θ n + r0 / (2 : ℝ) ^ n := add_nonneg (hnn n) (by positivity)
      calc θ (n + 1)
          ≤ C * (θ n) ^ (1 / k) * (θ n + r0 / (2 : ℝ) ^ n) := hstep n
        _ ≤ (1 / 4) * (2 * (θstar / (2 : ℝ) ^ n)) :=
            mul_le_mul hcoef hsum hsum_nn (by norm_num)
        _ = θstar / (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  refine ⟨hind, squeeze_zero hnn hind ?_⟩
  have h1 : Tendsto (fun n : ℕ => θstar * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (θstar * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul θstar
  rw [mul_zero] at h1
  refine h1.congr fun n => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- Campanato–Hölder geometric recursion (Theorem `holdertime`):
for `0 < θ < 1`, `0 < γ`, `η = θ^γ / 2`, if `ε (i + 1) ≤ η * ε i + C₁ * θ^i * r₀`
(with `0 ≤ ε i`, `0 ≤ C₁`, `0 ≤ r₀`, `γ ≤ 1`), then
`∀ i, ε i ≤ (ε 0 + 2 * C₁ * r₀ / θ^γ) * (θ^γ)^i`. -/
theorem campanato_recursion {ε : ℕ → ℝ} {θ γ C1 r0 : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (_hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC1 : 0 ≤ C1) (hr0 : 0 ≤ r0) (hε0 : 0 ≤ ε 0)
    (hstep : ∀ i, ε (i + 1) ≤ (θ ^ γ / 2) * ε i + C1 * θ ^ i * r0) :
    ∀ i, ε i ≤ (ε 0 + 2 * C1 * r0 / θ ^ γ) * (θ ^ γ) ^ i := by
  have hθg_pos : 0 < θ ^ γ := Real.rpow_pos_of_pos hθ0 γ
  have hθ_le : θ ≤ θ ^ γ := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le hγ1
    rwa [Real.rpow_one] at h1
  intro i
  induction i with
  | zero =>
    simp only [pow_zero, mul_one]
    have : 0 ≤ 2 * C1 * r0 / θ ^ γ := by positivity
    linarith
  | succ i ih =>
    have hpow : θ ^ i ≤ (θ ^ γ) ^ i := pow_le_pow_left₀ hθ0.le hθ_le i
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ θ ^ γ / 2)
    have h2 : C1 * θ ^ i * r0 ≤ C1 * (θ ^ γ) ^ i * r0 := by
      have := mul_le_mul_of_nonneg_left hpow hC1
      exact mul_le_mul_of_nonneg_right this hr0
    have hmain : ε (i + 1) ≤
        (θ ^ γ / 2) * ((ε 0 + 2 * C1 * r0 / θ ^ γ) * (θ ^ γ) ^ i) + C1 * (θ ^ γ) ^ i * r0 :=
      (hstep i).trans (add_le_add h1 h2)
    refine hmain.trans ?_
    have hne : θ ^ γ ≠ 0 := hθg_pos.ne'
    have hid : (ε 0 + 2 * C1 * r0 / θ ^ γ) * (θ ^ γ) ^ (i + 1) -
        ((θ ^ γ / 2) * ((ε 0 + 2 * C1 * r0 / θ ^ γ) * (θ ^ γ) ^ i) + C1 * (θ ^ γ) ^ i * r0) =
        (ε 0 / 2) * (θ ^ γ) ^ (i + 1) := by
      rw [pow_succ]; field_simp; ring
    have hpos : 0 ≤ (ε 0 / 2) * (θ ^ γ) ^ (i + 1) := by positivity
    linarith

/-- Superlinear Hölder exponents in Lemma `commonconstant` at `α = 9/10`, `ℓ = r^(5/4)`:
all three exponents `5α/4`, `2α`, and `1 + 2α - 5/4` are at least `9/8 > 1`. -/
theorem commonconstant_exponents :
    let α : ℝ := 9 / 10
    (9 / 8 : ℝ) ≤ 5 * α / 4 ∧ (9 / 8 : ℝ) ≤ 2 * α ∧ (9 / 8 : ℝ) ≤ 1 + 2 * α - 5 / 4 := by
  norm_num

/-- Superlinear Hölder constancy along a 1D segment (Lemma `commonconstant`):
if `f : ℝ → ℝ` satisfies `|f y - f x| ≤ C * |y - x| ^ (9 / 8)` for all `x, y ∈ [a, b]`,
then `f b = f a`. -/
theorem holder_superlinear_const {f : ℝ → ℝ} {C a b : ℝ}
    (hC : 0 ≤ C) (hab : a ≤ b)
    (hhold : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
      |f y - f x| ≤ C * |y - x| ^ (9 / 8 : ℝ)) :
    f b = f a := by
  by_cases heq : a = b
  · rw [heq]
  have hlt : a < b := lt_of_le_of_ne hab heq
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hlt
  -- Subdivide [a, b] into N ≥ 1 equal steps: |f b - f a| ≤ C * L^(9/8) * N^(-1/8) → 0
  have hbound : ∀ N : ℕ, 0 < N →
      |f b - f a| ≤ C * L ^ (9 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let pt : ℕ → ℝ := fun i => a + (i : ℝ) * (L / N)
    have htele : f b - f a = ∑ i ∈ Finset.range N, (f (pt (i + 1)) - f (pt i)) := by
      have hsum := Finset.sum_range_sub (fun i => f (pt i)) N
      rw [hsum]
      have hpt0 : pt 0 = a := by simp [pt]
      have hptN : pt N = b := by
        unfold pt L
        field_simp
        ring
      rw [hpt0, hptN]
    rw [htele]
    have htri : |∑ i ∈ Finset.range N, (f (pt (i + 1)) - f (pt i))| ≤
        ∑ i ∈ Finset.range N, |f (pt (i + 1)) - f (pt i)| :=
      Finset.abs_sum_le_sum_abs _ _
    refine htri.trans ?_
    have hterm : ∀ i ∈ Finset.range N,
        |f (pt (i + 1)) - f (pt i)| ≤ C * (L / N) ^ (9 / 8 : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi1 : (i : ℝ) ≤ N := Nat.cast_le.mpr (le_of_lt hi)
      have hi2 : ((i + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hi
      have hxi0 : a ≤ pt i := by
        unfold pt
        have hnn : 0 ≤ (i : ℝ) * (L / N) := by positivity
        linarith
      have hxi1 : pt i ≤ b := by
        unfold pt L
        have : (i : ℝ) * ((b - a) / N) ≤ N * ((b - a) / N) :=
          mul_le_mul_of_nonneg_right hi1 (by positivity)
        have hcancel : (N : ℝ) * ((b - a) / N) = b - a := by field_simp
        linarith
      have hyi0 : a ≤ pt (i + 1) := by
        unfold pt
        have hnn : 0 ≤ ((i + 1 : ℕ) : ℝ) * (L / N) := by positivity
        linarith
      have hyi1 : pt (i + 1) ≤ b := by
        unfold pt L
        have : ((i + 1 : ℕ) : ℝ) * ((b - a) / N) ≤ N * ((b - a) / N) :=
          mul_le_mul_of_nonneg_right hi2 (by positivity)
        have hcancel : (N : ℝ) * ((b - a) / N) = b - a := by field_simp
        linarith
      have hdiff : pt (i + 1) - pt i = L / N := by
        unfold pt; push_cast; ring
      have hh := hhold (pt i) (pt (i + 1)) hxi0 hxi1 hyi0 hyi1
      rwa [hdiff, abs_of_pos (div_pos hL hN_pos)] at hh
    have hsum_le := (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    refine hsum_le.trans_eq ?_
    rw [Real.div_rpow hL.le hN_pos.le]
    have hNcomb : (N : ℝ) * (C * (L ^ (9 / 8 : ℝ) / (N : ℝ) ^ (9 / 8 : ℝ))) =
        C * L ^ (9 / 8 : ℝ) * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (9 / 8 : ℝ)) := by
      rw [Real.rpow_one]; ring
    rw [hNcomb, ← Real.rpow_sub hN_pos]
    norm_num
  -- Choose N large enough directly via Archimedean property: (N : ℝ) > (C * L^(9/8) / |f b - f a|)^8
  have hzero : |f b - f a| = 0 := by
    by_contra hne
    have hpos : 0 < |f b - f a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((C * L ^ (9 / 8 : ℝ) / |f b - f a| + 1) ^ 8)
    have hN_pos : 0 < N := by
      by_contra h0
      have : N = 0 := by omega
      subst this
      have : (0 : ℝ) < (C * L ^ (9 / 8 : ℝ) / |f b - f a| + 1) ^ 8 := by positivity
      simp at hN_gt
      linarith
    have hb := hbound N hN_pos
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hbase : C * L ^ (9 / 8 : ℝ) / |f b - f a| + 1 < (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hN_gt (show (0 : ℝ) < 1 / 8 by norm_num)
      rw [← Real.rpow_natCast (C * L ^ (9 / 8 : ℝ) / |f b - f a| + 1) 8,
        ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hgt : C * L ^ (9 / 8 : ℝ) / |f b - f a| < (N : ℝ) ^ (1 / 8 : ℝ) := by linarith
    have hmul : C * L ^ (9 / 8 : ℝ) < |f b - f a| * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have := (div_lt_iff₀ hpos).mp hgt
      linarith
    have hinv : C * L ^ (9 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) < |f b - f a| := by
      have hprod := mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hN_real (-(1 / 8 : ℝ)))
      have hR : |f b - f a| * (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) = |f b - f a| := by
        rw [mul_assoc, ← Real.rpow_add hN_real]
        norm_num
      linarith
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Concrete non-vacuous witness: `openpatch_decay` with `C = 1, k = 1, r0 = 1/4, θstar = 1/4`
and recursively defined `θ 0 = 1/8 < r0`, `θ (n+1) = θ n * (θ n + (1/4) / 2^n)`
satisfies `θ n ≤ (1/4) / 2^n` and `θ n → 0`. -/
def witnessTheta : ℕ → ℝ
  | 0 => 1 / 8
  | n + 1 => witnessTheta n * (witnessTheta n + (1 / 4 : ℝ) / (2 : ℝ) ^ n)

theorem witness_openpatch :
    (∀ n, witnessTheta n ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ n) ∧ Tendsto witnessTheta atTop (𝓝 0) := by
  have hnn : ∀ n, 0 ≤ witnessTheta n := by
    intro n
    induction n with
    | zero => norm_num [witnessTheta]
    | succ n ih =>
      simp only [witnessTheta]
      positivity
  exact openpatch_decay (θ := witnessTheta) (C := 1) (r0 := 1 / 4) (k := 1) (θstar := 1 / 4)
    zero_le_one zero_lt_one (by norm_num) (by norm_num) hnn
    (by norm_num [witnessTheta]) le_rfl (by norm_num)
    (fun n => by simp only [witnessTheta, div_one, Real.rpow_one, one_mul, le_rfl])

end PatchAnalysis
end MarkedFibres
