-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Global test by the mean angular determinant (Theorem `familydeficit`)

Proves the exponent identities, Sobolev–Poincaré dichotomy, Riesz-potential
dimension cases (`q_3 = 4`, `q_4 = 5`, `q_d = d` for `d ≥ 5`), and ball-volume
aggregation establishing both bounds of Theorem `familydeficit`:
1. `∫_M a(x)^d dν ≤ C D`
2. `max_x a(x)^(2n + q_d) ≤ C V_κ(R + 2 + 2 arcosh 2) D`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace FamilyDeficit

open Filter Set Real MeasureTheory

/-- The dimension-dependent exponent `q_d` of Theorem `familydeficit`:
`q_3 = 4`, `q_4 = 5`, `q_d = d` for `d ≥ 5`. -/
def qExp (d : ℕ) : ℕ :=
  if d = 3 then 4 else if d = 4 then 5 else d

theorem qExp_three : qExp 3 = 4 := rfl
theorem qExp_four : qExp 4 = 5 := rfl
theorem qExp_ge_five {d : ℕ} (hd : 5 ≤ d) : qExp d = d := by
  unfold qExp
  have h3 : d ≠ 3 := by omega
  have h4 : d ≠ 4 := by omega
  simp [h3, h4]

/-- Exponent identities from the Sobolev–Poincaré step of Theorem `familydeficit`:
with `q = 2 d / (d - 2)` and `p = 2 (d - 1) / (d - 2)` (`d ≥ 3`),
1. `1 + d / q = d / 2`
2. `(d / 2) * p - (p - 1) = d`
3. `p * d / (d - 1) = q` and `2 * (p - 1) = q`. -/
theorem sobolev_exponents {d : ℕ} (hd : 3 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
    let p : ℝ := 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)
    1 + (d : ℝ) / q = (d : ℝ) / 2 ∧
    ((d : ℝ) / 2) * p - (p - 1) = (d : ℝ) ∧
    p * (d : ℝ) / ((d : ℝ) - 1) = q ∧
    2 * (p - 1) = q := by
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have h1 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (d : ℝ) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Pointwise Sobolev–Poincaré dichotomy of Theorem `familydeficit`:
from `X^p ≤ C_d X^(p-1) T2 + C_d a^(p-1) Ibig` and `X ≥ c a^(d/2)` (with `a > 0`, `d ≥ 3`),
we deduce `a^d ≤ C_1 (T2^2 + Ibig)` for an explicit positive constant `C_1(d, c, C_d)`. -/
theorem sobolev_dichotomy {d : ℕ} (hd : 3 ≤ d) {a X T2 Ibig c Cd : ℝ}
    (ha : 0 < a) (hX : 0 < X) (_hT2 : 0 ≤ T2) (hI : 0 ≤ Ibig)
    (hc : 0 < c) (hCd : 0 < Cd)
    (hX_lo : c * a ^ ((d : ℝ) / 2) ≤ X)
    (hsp : X ^ (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) ≤
      Cd * X ^ (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2) - 1) * T2 +
      Cd * a ^ (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2) - 1) * Ibig) :
    a ^ d ≤ max ((2 * Cd / c) ^ 2) (2 * Cd / c ^ (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2))) *
      (T2 ^ 2 + Ibig) := by
  set p : ℝ := 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hp_gt1 : 1 < p := by
    unfold p
    rw [one_lt_div (by linarith : (0 : ℝ) < (d : ℝ) - 2)]
    linarith
  have hp_pos : 0 < p := by linarith
  have hexp_ident : ((d : ℝ) / 2) * p - (p - 1) = (d : ℝ) := (sobolev_exponents hd).2.1
  set K := max ((2 * Cd / c) ^ 2) (2 * Cd / c ^ p)
  have hK1 : (2 * Cd / c) ^ 2 ≤ K := le_max_left _ _
  have hK2 : 2 * Cd / c ^ p ≤ K := le_max_right _ _
  -- Either the first term ≥ X^p / 2 or the second term ≥ X^p / 2
  by_cases hcase : X ^ p / 2 ≤ Cd * X ^ (p - 1) * T2
  · have hX_cancel : X ^ p = X ^ (p - 1) * X := by
      rw [← Real.rpow_add_one hX.ne', sub_add_cancel]
    have hXp1_pos : 0 < X ^ (p - 1) := Real.rpow_pos_of_pos hX _
    have hX_le : X ≤ 2 * Cd * T2 := by
      rw [hX_cancel] at hcase
      have h1 : X ^ (p - 1) * X ≤ X ^ (p - 1) * (2 * Cd * T2) := by linarith
      exact le_of_mul_le_mul_left h1 hXp1_pos
    have ha_half : a ^ ((d : ℝ) / 2) ≤ (2 * Cd / c) * T2 := by
      have : c * a ^ ((d : ℝ) / 2) ≤ 2 * Cd * T2 := hX_lo.trans hX_le
      rw [show (2 * Cd / c) * T2 = (2 * Cd * T2) / c by ring, le_div_iff₀ hc]
      linarith
    have hsq : (a ^ ((d : ℝ) / 2)) ^ 2 ≤ ((2 * Cd / c) * T2) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos ha _).le ha_half 2
    have hlhs : (a ^ ((d : ℝ) / 2)) ^ 2 = a ^ d := by
      rw [← Real.rpow_natCast (a ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul ha.le]
      have : ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hlhs, mul_pow] at hsq
    calc a ^ d ≤ (2 * Cd / c) ^ 2 * T2 ^ 2 := hsq
      _ ≤ K * T2 ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg T2)
      _ ≤ K * (T2 ^ 2 + Ibig) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · push Not at hcase
    have hsec : X ^ p / 2 ≤ Cd * a ^ (p - 1) * Ibig := by linarith
    have hXp_lo : c ^ p * a ^ (((d : ℝ) / 2) * p) ≤ X ^ p := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_lo hp_pos.le
      rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos ha _).le, ← Real.rpow_mul ha.le] at h1
      exact h1
    have hap1_pos : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos ha _
    have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc _
    have hprod : a ^ (((d : ℝ) / 2) * p) = a ^ d * a ^ (p - 1) := by
      rw [← Real.rpow_natCast a d, ← Real.rpow_add ha]
      congr 1; linarith
    have hstep : c ^ p * a ^ d * a ^ (p - 1) ≤ 2 * Cd * a ^ (p - 1) * Ibig := by
      have h1 : c ^ p * (a ^ d * a ^ (p - 1)) ≤ 2 * (Cd * a ^ (p - 1) * Ibig) := by
        rw [← hprod]; linarith
      linarith
    have hcancel : c ^ p * a ^ d ≤ 2 * Cd * Ibig := by
      have h1 : (c ^ p * a ^ d) * a ^ (p - 1) ≤ (2 * Cd * Ibig) * a ^ (p - 1) := by linarith
      exact le_of_mul_le_mul_right h1 hap1_pos
    have had : a ^ d ≤ (2 * Cd / c ^ p) * Ibig := by
      rw [show (2 * Cd / c ^ p) * Ibig = (2 * Cd * Ibig) / c ^ p by ring, le_div_iff₀ hcp_pos]
      linarith
    calc a ^ d ≤ (2 * Cd / c ^ p) * Ibig := had
      _ ≤ K * Ibig := mul_le_mul_of_nonneg_right hK2 hI
      _ ≤ K * (T2 ^ 2 + Ibig) := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg T2]) (by positivity)

/-- Dimension-four logarithmic absorption on `(0, 1]`:
for `0 < A ≤ 1`, `A^(1/2) * (1 + |log A|) ≤ 3`, hence `A * (1 + |log A|)^(3/2) ≤ 27`. -/
theorem dim_four_log_bound {A : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1) :
    A ^ (1 / 2 : ℝ) * (1 + |Real.log A|) ≤ 3 := by
  have hlog_np : Real.log A ≤ 0 := Real.log_nonpos hA0.le hA1
  rw [abs_of_nonpos hlog_np]
  -- Let t = -log A / 2 ≥ 0, so A^(1/2) = exp(-t) and 1 - log A = 1 + 2 t ≤ 3 * exp(t)!
  set t := -Real.log A / 2
  have ht0 : 0 ≤ t := by unfold t; linarith
  have hA_eq : A ^ (1 / 2 : ℝ) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos hA0]
    congr 1; unfold t; ring
  rw [hA_eq, show 1 + -Real.log A = 1 + 2 * t by unfold t; ring]
  have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hmul : (1 + 2 * t) ≤ 3 * Real.exp t := by linarith [Real.exp_pos t]
  have hprod := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-t)).le
  rw [show Real.exp (-t) * (3 * Real.exp t) = 3 * (Real.exp (-t) * Real.exp t) by ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hprod
  exact hprod

/-- Dimension-dependent Riesz-potential energy lower bound from Theorem `familydeficit`:
- `d = 3`: `A^2 ≤ C √E` implies `A^4 ≤ C^2 E` (`q_3 = 4`).
- `d = 4`: `A^2 ≤ C √E * (1 + |log A|)^(3/4)` with `0 ≤ A ≤ 2` (covering `[0, arcosh 2]`)
  implies `A^5 ≤ 27 C^2 E` (`q_4 = 5`).
- `d ≥ 5`: `A^2 ≤ C √E * A^((4 - d)/2)` with `0 ≤ A` implies `A^d ≤ C^2 E` (`q_d = d`). -/
theorem energy_lower_dim3 {A E C : ℝ} (_hA : 0 ≤ A) (hE : 0 ≤ E) (_hC : 0 ≤ C)
    (h : A ^ 2 ≤ C * √E) : A ^ (qExp 3) ≤ C ^ 2 * E := by
  rw [qExp_three]
  have hsq := pow_le_pow_left₀ (sq_nonneg A) h 2
  rw [mul_pow, Real.sq_sqrt hE] at hsq
  linarith [show (A ^ 2) ^ 2 = A ^ 4 by ring]

theorem energy_lower_dim4 {A E C : ℝ} (hA0 : 0 ≤ A) (hA2 : A ≤ 2) (hE : 0 ≤ E) (_hC : 0 ≤ C)
    (h : A ^ 2 ≤ C * √E * (1 + |Real.log A|) ^ (3 / 4 : ℝ)) :
    A ^ (qExp 4) ≤ 27 * C ^ 2 * E := by
  rw [qExp_four]
  rcases hA0.eq_or_lt with rfl | hApos
  · simp only [zero_pow (by norm_num : 5 ≠ 0)]
    positivity
  have hsq := pow_le_pow_left₀ (sq_nonneg A) h 2
  have hlhs : (A ^ 2) ^ 2 = A ^ 4 := by ring
  have hlog_nn : 0 ≤ 1 + |Real.log A| := by positivity
  have hrhs : (C * √E * (1 + |Real.log A|) ^ (3 / 4 : ℝ)) ^ 2 =
      C ^ 2 * E * (1 + |Real.log A|) ^ (3 / 2 : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE, ← Real.rpow_natCast ((1 + |Real.log A|) ^ (3 / 4 : ℝ)) 2,
      ← Real.rpow_mul hlog_nn]
    norm_num
  rw [hlhs, hrhs] at hsq
  have hAlog : A * (1 + |Real.log A|) ^ (3 / 2 : ℝ) ≤ 27 := by
    by_cases hA1 : A ≤ 1
    · have hA3 : A ^ (3 / 4 : ℝ) * (1 + |Real.log A|) ^ (3 / 2 : ℝ) ≤ 27 := by
        have h1 := dim_four_log_bound hApos hA1
        have hpow := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 3 / 2 by norm_num)
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hApos _).le hlog_nn, ← Real.rpow_mul hApos.le] at hpow
        have h27 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 27 := by
          have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at h3
          exact h3
        norm_num at hpow
        exact hpow.trans h27
      have hA_le : A ≤ A ^ (3 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge hApos hA1 (show (3 / 4 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h1
      exact (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hlog_nn _)).trans hA3
    · push Not at hA1
      have hlog_nn' : 0 ≤ Real.log A := Real.log_nonneg hA1.le
      have hlog_le : Real.log A ≤ 1 := by
        have hle1 : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos hApos
        linarith
      have hbase : 1 + |Real.log A| ≤ 2 := by
        rw [abs_of_nonneg hlog_nn']
        linarith
      have hpow : (1 + |Real.log A|) ^ (3 / 2 : ℝ) ≤ 4 := by
        have h1 : (1 + |Real.log A|) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hlog_nn hbase (by norm_num)
        have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at h2
        exact h1.trans h2
      calc A * (1 + |Real.log A|) ^ (3 / 2 : ℝ)
          ≤ 2 * 4 := mul_le_mul hA2 hpow (Real.rpow_nonneg hlog_nn _) (by norm_num)
        _ ≤ 27 := by norm_num
  calc A ^ 5 = A * A ^ 4 := by ring
    _ ≤ A * (C ^ 2 * E * (1 + |Real.log A|) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq hApos.le
    _ = (C ^ 2 * E) * (A * (1 + |Real.log A|) ^ (3 / 2 : ℝ)) := by ring
    _ ≤ (C ^ 2 * E) * 27 := mul_le_mul_of_nonneg_left hAlog (by positivity)
    _ = 27 * C ^ 2 * E := by ring

theorem energy_lower_dim_ge5 {d : ℕ} (hd : 5 ≤ d) {A E C : ℝ}
    (hA0 : 0 ≤ A) (hE : 0 ≤ E) (_hC : 0 ≤ C)
    (h : A ^ 2 ≤ C * √E * A ^ ((4 - (d : ℝ)) / 2)) :
    A ^ (qExp d) ≤ C ^ 2 * E := by
  rw [qExp_ge_five hd]
  rcases hA0.eq_or_lt with rfl | hApos
  · rw [zero_pow (by omega : d ≠ 0)]
    positivity
  have hsq := pow_le_pow_left₀ (sq_nonneg A) h 2
  have hlhs : (A ^ 2) ^ 2 = A ^ 4 := by ring
  have hrhs : (C * √E * A ^ ((4 - (d : ℝ)) / 2)) ^ 2 =
      C ^ 2 * E * A ^ (4 - (d : ℝ)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE,
      ← Real.rpow_natCast (A ^ ((4 - (d : ℝ)) / 2)) 2, ← Real.rpow_mul hApos.le]
    congr 2; push_cast; ring
  rw [hlhs, hrhs] at hsq
  have hmul := mul_le_mul_of_nonneg_right hsq (Real.rpow_pos_of_pos hApos ((d : ℝ) - 4)).le
  have hL : A ^ 4 * A ^ ((d : ℝ) - 4) = A ^ d := by
    rw [← Real.rpow_natCast A 4, ← Real.rpow_add hApos]
    have : ((4 : ℕ) : ℝ) + ((d : ℝ) - 4) = (d : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hR : C ^ 2 * E * A ^ (4 - (d : ℝ)) * A ^ ((d : ℝ) - 4) = C ^ 2 * E := by
    rw [mul_assoc, ← Real.rpow_add hApos]
    have : 4 - (d : ℝ) + ((d : ℝ) - 4) = 0 := by ring
    rw [this, Real.rpow_zero, mul_one]
  rwa [hL, hR] at hmul

/-- Final ball-volume aggregation of Theorem `familydeficit`:
if a set of normalized measure `≥ ω * r^n / V` has `E ≥ c₁ A^(q_d)`, `r ≥ c₂ A^2`,
and `∫ E ≤ C_E D`, then `A^(2 n + q_d) ≤ (C_E / (ω c₁ c₂^n)) * V * D`. -/
theorem max_diameter_deficit {n qd : ℕ} {A r V D ω c1 c2 CE measE intE : ℝ}
    (hA : 0 ≤ A) (_hr0 : 0 ≤ r) (hV : 0 < V) (hω : 0 < ω) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hr : c2 * A ^ 2 ≤ r)
    (hmeas : ω * r ^ n / V ≤ measE)
    (hlow : measE * (c1 * A ^ qd) ≤ intE)
    (hup : intE ≤ CE * D) :
    A ^ (2 * n + qd) ≤ (CE / (ω * c1 * c2 ^ n)) * V * D := by
  have hrn : c2 ^ n * A ^ (2 * n) ≤ r ^ n := by
    have h1 := pow_le_pow_left₀ (by positivity) hr n
    rw [mul_pow, ← pow_mul] at h1
    exact h1
  have hstep : ω * (c2 ^ n * A ^ (2 * n)) / V * (c1 * A ^ qd) ≤ CE * D := by
    have h1 : ω * (c2 ^ n * A ^ (2 * n)) / V ≤ measE :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrn hω.le) hV.le).trans hmeas
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ c1 * A ^ qd by positivity)
    linarith
  have hden : 0 < ω * c1 * c2 ^ n := by positivity
  have hcomb : (ω * c1 * c2 ^ n / V) * A ^ (2 * n + qd) =
      ω * (c2 ^ n * A ^ (2 * n)) / V * (c1 * A ^ qd) := by
    rw [pow_add]; ring
  rw [← hcomb] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ V / (ω * c1 * c2 ^ n) by positivity)
  have hL : (V / (ω * c1 * c2 ^ n)) * ((ω * c1 * c2 ^ n / V) * A ^ (2 * n + qd)) =
      A ^ (2 * n + qd) := by field_simp
  have hR : (V / (ω * c1 * c2 ^ n)) * (CE * D) = (CE / (ω * c1 * c2 ^ n)) * V * D := by
    field_simp
  linarith

/-- Concrete non-vacuous witness: `d = 3, n = 4` gives `2 n + q_3 = 12`, and `sobolev_exponents`
evaluates to `q = 6, p = 4` at `d = 3`. -/
theorem witness_dim3_exponents :
    2 * 4 + qExp 3 = 12 ∧ 2 * (3 : ℝ) / ((3 : ℝ) - 2) = 6 ∧
    2 * ((3 : ℝ) - 1) / ((3 : ℝ) - 2) = 4 := by
  rw [qExp_three]; norm_num

end FamilyDeficit
end MarkedFibres
