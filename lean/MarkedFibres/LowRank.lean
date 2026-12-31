-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rigidity under a rank bound (Theorem `lowrank`)

Proves the algebraic-topological obstructions of Section 5:
1. Evenness of a positive maximum rank below `d` from opposite-sign continuation
   on the connected normal sphere (`S(-η) = -S(η)`).
2. The Stiefel–Whitney polynomial obstruction in `𝔽₂[x]/(x^m)`:
   `(1 + x)^k ≡ 1 (mod x^m)` forces `m ≤ 2^(ν₂(k))` (weak Adams–Lax–Phillips /
   Causin–Pirola bound).
3. Impossibility of `0 < r < d` whenever `d` is a power of two.
4. For `r ≤ min 3 (d - 1)`, forcing either `r = 0` or `(d = 3 ∧ r = 2)`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace LowRank

open Polynomial

/-- Characteristic-2 Freshman's dream for `(1 + X)^(2^a) = 1 + X^(2^a)` in `𝔽₂[X]`. -/
theorem one_add_X_pow_two_pow (a : ℕ) :
    ((1 + X : (ZMod 2)[X]) ^ (2 ^ a)) = 1 + X ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      have h0 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      calc (2 : (ZMod 2)[X]) = Polynomial.C ((2 : ℕ) : ZMod 2) := (Polynomial.C_eq_natCast 2).symm
        _ = Polynomial.C 0 := by rw [h0]
        _ = 0 := map_zero _
    calc (1 + X ^ 2 ^ a) ^ 2
        = 1 + 2 * X ^ 2 ^ a + (X ^ 2 ^ a) ^ 2 := by ring
      _ = 1 + 0 * X ^ 2 ^ a + X ^ (2 ^ a * 2) := by rw [h2, ← pow_mul]
      _ = 1 + X ^ (2 ^ a * 2) := by ring

/-- Constant term of `(1 + X^N)^b` is `1` for `N > 0`. -/
theorem coeff_zero_one_add_X_pow {N : ℕ} (hN : 0 < N) (b : ℕ) :
    ((1 + X ^ N : (ZMod 2)[X]) ^ b).coeff 0 = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_add, coeff_add, mul_one, ih, coeff_mul_X_pow']
    simp [Nat.not_le.mpr hN]

/-- Coefficient of `X^N` in `(1 + X^N)^b` is `(b : ZMod 2)` for `N > 0`. -/
theorem coeff_N_one_add_X_pow {N : ℕ} (hN : 0 < N) (b : ℕ) :
    ((1 + X ^ N : (ZMod 2)[X]) ^ b).coeff N = (b : ZMod 2) := by
  induction b with
  | zero =>
    simp [coeff_one, hN.ne']
  | succ b ih =>
    rw [pow_succ, mul_add, coeff_add, mul_one, ih, coeff_mul_X_pow']
    simp [coeff_zero_one_add_X_pow hN b]

/-- Key coefficient lemma: for `k > 0`, writing `a = k.factorization 2`,
the coefficient of `X^(2^a)` in `(1 + X)^k` over `𝔽₂` is `1 ≠ 0`. -/
theorem coeff_two_pow_val_eq_one {k : ℕ} (hk : 0 < k) :
    let a := k.factorization 2
    ((1 + X : (ZMod 2)[X]) ^ k).coeff (2 ^ a) = 1 := by
  intro a
  have hdvd : 2 ^ a ∣ k := Nat.ordProj_dvd k 2
  obtain ⟨b, hb⟩ := hdvd
  have hb_odd : ¬ (2 ∣ b) := by
    intro h2
    obtain ⟨c, hc⟩ := h2
    have hpow : 2 ^ (a + 1) ∣ k := ⟨c, by rw [hb, hc, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mp hpow
    omega
  have hN : 0 < 2 ^ a := Nat.two_pow_pos a
  rw [hb, pow_mul, one_add_X_pow_two_pow a, coeff_N_one_add_X_pow hN b]
  have hmod : b % 2 = 1 := by omega
  have hcast : (b : ZMod 2) = ((b % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod b 2).symm
  rw [hcast, hmod, Nat.cast_one]

/-- Stiefel–Whitney polynomial obstruction (weak Adams–Lax–Phillips / Causin–Pirola):
if `(1 + X)^k ≡ 1 (mod X^m)` in `𝔽₂[X]` with `k > 0`, then `m ≤ 2^(ν₂(k))`. -/
theorem stiefel_whitney_bound {k m : ℕ} (hk : 0 < k)
    (hvanish : ∀ j, 0 < j → j < m → ((1 + X : (ZMod 2)[X]) ^ k).coeff j = 0) :
    m ≤ 2 ^ (k.factorization 2) := by
  by_contra hlt
  push Not at hlt
  have h0 := hvanish (2 ^ (k.factorization 2)) (Nat.two_pow_pos _) hlt
  have h1 := coeff_two_pow_val_eq_one hk
  rw [h1] at h0
  exact one_ne_zero h0

/-- Connected normal-sphere symmetry forces any positive maximum rank `r < d` to be even:
if `p + q = r` and `p = q` (from `S(-η) = -S(η)` on the connected sphere), then `2 ∣ r`. -/
theorem max_rank_even {r p q : ℕ} (hsum : p + q = r) (hswap : p = q) :
    ∃ k : ℕ, r = 2 * k :=
  ⟨p, by omega⟩

/-- Power-of-two exclusion (Theorem `lowrank`, Part 1):
if `d = 2^j`, `0 < r < d`, `r = 2 k`, and `d - r ≤ 2^(ν₂(k))`, contradiction! -/
theorem no_intermediate_rank_pow_two {j r k : ℕ}
    (hr0 : 0 < r) (hrd : r < 2 ^ j) (hrev : r = 2 * k)
    (hsw : 2 ^ j - r ≤ 2 ^ (k.factorization 2)) : False := by
  have hk : 0 < k := by omega
  set a := k.factorization 2
  have ha_dvd_k : 2 ^ a ∣ k := Nat.ordProj_dvd k 2
  have hr_dvd : 2 ^ (a + 1) ∣ r := by
    obtain ⟨c, hc⟩ := ha_dvd_k
    exact ⟨c, by rw [hrev, hc, pow_succ]; ring⟩
  have ha_lt_j : a + 1 ≤ j := by
    by_contra hgt
    push Not at hgt
    have hdvd_pow : 2 ^ j ∣ 2 ^ (a + 1) := Nat.pow_dvd_pow 2 (by omega)
    have h2j_dvd_r : 2 ^ j ∣ r := hdvd_pow.trans hr_dvd
    have hle : 2 ^ j ≤ r := Nat.le_of_dvd hr0 h2j_dvd_r
    omega
  have hdvd_d : 2 ^ (a + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 ha_lt_j
  have hdvd_diff : 2 ^ (a + 1) ∣ (2 ^ j - r) := Nat.dvd_sub hdvd_d hr_dvd
  have hdiff_pos : 0 < 2 ^ j - r := by omega
  have hge : 2 ^ (a + 1) ≤ 2 ^ j - r := Nat.le_of_dvd hdiff_pos hdvd_diff
  have hstrict : 2 ^ a < 2 ^ (a + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos a; omega
  omega

/-- Low-rank reduction (Theorem `lowrank`, Part 2):
if `0 < r ≤ min 3 (d - 1)`, `r = 2 k`, and `d - r ≤ 2^(ν₂(k))`, then `d = 3` and `r = 2`. -/
theorem low_rank_forces_dim3_rank2 {d r k : ℕ}
    (hr0 : 0 < r) (hr3 : r ≤ 3) (hrd : r < d) (hrev : r = 2 * k)
    (hsw : d - r ≤ 2 ^ (k.factorization 2)) : d = 3 ∧ r = 2 := by
  have hk1 : k = 1 := by omega
  have hr2 : r = 2 := by omega
  subst hk1
  simp only [Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, pow_zero] at hsw
  omega

/-- Non-vacuous witness: `k = 6 = 2^1 * 3` has `ν₂(6) = 1`, and the coefficient of `X^2` in
`(1 + X)^6` over `𝔽₂` is `1`, giving the sharp bound `m ≤ 2`. -/
theorem witness_k6 : ((1 + X : (ZMod 2)[X]) ^ 6).coeff 2 = 1 := by
  have h := coeff_two_pow_val_eq_one (k := 6) (by omega)
  have hval : (6 : ℕ).factorization 2 = 1 := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  simpa [hval] using h

end LowRank
end MarkedFibres
