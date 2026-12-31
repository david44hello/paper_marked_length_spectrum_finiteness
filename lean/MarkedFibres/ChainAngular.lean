-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Dyadic chain angular criterion (Lemma `chainangular`)

Proves Lemma `chainangular` of Section 16:
1. Elementary logarithm bound `-2 log(√(1 - x^2/4)) ≤ (1/2) x^2` for `0 ≤ x ≤ 1`.
2. Finite-chain telescoping bound from the two-endpoint inequalities
   `b(v) + b(-v) ≥ 0` and `b(v) + b(j) ≤ C_pair ‖u(v) + u(j)‖^2` (when `‖u(v) + u(j)‖ ≤ 1`).
3. Dyadic partition cost estimate `∑_{j < J} (s_j^2 / N_j + N_j s_j^{-d} η) ≤ 12 r^2`
   for all `d ≥ 3` whenever `η ≤ r^(d+2)` and `r = 2^{-J}`.
4. Probabilistic existence of a low-cost endpoint pair `(q, -q)` and the resulting
   angular gap `m^((d+2)/2) ≤ C_d ∫ ‖u(v) - R v‖^2 dμ(v)`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace ChainAngular

open Filter Set Real MeasureTheory Finset
open scoped Topology

/-- Elementary hinge-comparison log bound: for `0 ≤ t ≤ 1/4`, `-log(1 - t) ≤ 2 t`. -/
theorem neg_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hexp : Real.exp (-2 * t) ≤ 1 - t := by
    have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by
      have := Real.add_one_le_exp (2 * t)
      linarith
    have h2 : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [h2]
    have hpos1 : 0 < 1 + 2 * t := by linarith
    have hinv : (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ :=
      inv_anti₀ hpos1 h1
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀ hpos1]
    nlinarith
  have hlog := Real.log_le_log (Real.exp_pos (-2 * t)) hexp
  rw [Real.log_exp] at hlog
  linarith

/-- Chord-to-log inequality from the proof of Lemma `chainangular`:
for `0 ≤ x ≤ 1`, `-2 log(√(1 - x^2 / 4)) ≤ (1/2) x^2`. -/
theorem chord_log_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -2 * Real.log (√(1 - x ^ 2 / 4)) ≤ (1 / 2 : ℝ) * x ^ 2 := by
  have ht0 : 0 ≤ x ^ 2 / 4 := by positivity
  have ht1 : x ^ 2 / 4 ≤ 1 / 4 := by nlinarith
  have hpos : 0 ≤ 1 - x ^ 2 / 4 := by linarith
  rw [Real.log_sqrt hpos]
  have h := neg_log_one_sub_le ht0 ht1
  linarith

/-- Pairwise error function `e(v) = ‖u(v) - R v‖^2 + ‖u(-v) + R v‖^2`. -/
def pairErr {S E : Type} [NormedAddCommGroup E] (rev : S → S) (u R : S → E) (v : S) : ℝ :=
  ‖u v - R v‖ ^ 2 + ‖u (rev v) + R v‖ ^ 2

theorem pairErr_nonneg {S E : Type} [NormedAddCommGroup E] (rev : S → S) (u R : S → E) (v : S) :
    0 ≤ pairErr rev u R v := by
  unfold pairErr; positivity

/-- Cauchy–Schwarz for norms of sums of two and three vectors. -/
theorem norm_add_sq_le {E : Type} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem norm_add3_sq_le {E : Type} [NormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_add_le (x + y) z, norm_add_le x y]
  have h2 : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
    nlinarith [norm_nonneg (x + y + z), norm_nonneg x, norm_nonneg y, norm_nonneg z]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

/-- Chain cost of a finite sequence `q : Fin (L + 1) → S` starting near `z = u v`. -/
def chainCost {S E : Type} [NormedAddCommGroup E] (rev : S → S) (u R : S → E)
    {L : ℕ} (v : S) (q : Fin (L + 1) → S) : ℝ :=
  ‖u v - R (q 0)‖ ^ 2 +
  (∑ i : Fin L, ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2) +
  (∑ i : Fin (L + 1), pairErr rev u R (q i))

theorem chainCost_nonneg {S E : Type} [NormedAddCommGroup E] (rev : S → S) (u R : S → E)
    {L : ℕ} (v : S) (q : Fin (L + 1) → S) : 0 ≤ chainCost rev u R v q := by
  unfold chainCost
  refine add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => pairErr_nonneg rev u R _)

/-- Finite-chain telescoping bound: if the chain cost is at most `1/6`, then
`b v - b (q (Fin.last L)) ≤ 6 * C_pair * chainCost rev u R v q`. -/
theorem chain_telescope {S E : Type} [NormedAddCommGroup E]
    (rev : S → S) (u R : S → E) (b : S → ℝ) {C_pair : ℝ} (hC : 0 ≤ C_pair)
    (hanti : ∀ x, 0 ≤ b x + b (rev x))
    (hpair : ∀ x y, ‖u x + u y‖ ≤ 1 → b x + b y ≤ C_pair * ‖u x + u y‖ ^ 2)
    {L : ℕ} (v : S) (q : Fin (L + 1) → S)
    (hsmall : chainCost rev u R v q ≤ 1 / 6) :
    b v - b (q (Fin.last L)) ≤ 6 * C_pair * chainCost rev u R v q := by
  have hsum_step : ∀ i : Fin L,
      ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2 ≤
        ∑ j : Fin L, ‖R (q j.succ) - R (q j.castSucc)‖ ^ 2 := fun i =>
    Finset.single_le_sum (f := fun j => ‖R (q j.succ) - R (q j.castSucc)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsum_err : ∀ i : Fin (L + 1),
      pairErr rev u R (q i) ≤ ∑ j : Fin (L + 1), pairErr rev u R (q j) := fun i =>
    Finset.single_le_sum (fun j _ => pairErr_nonneg rev u R _) (Finset.mem_univ i)
  have h0_le : ‖u v - R (q 0)‖ ^ 2 + pairErr rev u R (q 0) ≤ chainCost rev u R v q := by
    unfold chainCost
    have h1 := hsum_err 0
    have h2 : 0 ≤ ∑ j : Fin L, ‖R (q j.succ) - R (q j.castSucc)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- Step 0: b v - b (q 0) ≤ C_pair * 2 * (‖u v - R (q 0)‖^2 + e (q 0))
  have hstep0 : b v - b (q 0) ≤ 2 * C_pair * (‖u v - R (q 0)‖ ^ 2 + pairErr rev u R (q 0)) := by
    have hdec : u v + u (rev (q 0)) = (u v - R (q 0)) + (u (rev (q 0)) + R (q 0)) := by abel
    have hnsq : ‖u v + u (rev (q 0))‖ ^ 2 ≤
        2 * (‖u v - R (q 0)‖ ^ 2 + pairErr rev u R (q 0)) := by
      rw [hdec]
      have h1 := norm_add_sq_le (u v - R (q 0)) (u (rev (q 0)) + R (q 0))
      unfold pairErr
      nlinarith [sq_nonneg ‖u (q 0) - R (q 0)‖]
    have hn1 : ‖u v + u (rev (q 0))‖ ≤ 1 := by
      have : ‖u v + u (rev (q 0))‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (u v + u (rev (q 0)))]
    have hp := hpair v (rev (q 0)) hn1
    have ha := hanti (q 0)
    have hmul := mul_le_mul_of_nonneg_left hnsq hC
    linarith
  -- Step i -> i+1
  have hstepi : ∀ i : Fin L,
      b (q i.castSucc) - b (q i.succ) ≤
        3 * C_pair * (pairErr rev u R (q i.castSucc) +
          ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2 + pairErr rev u R (q i.succ)) := by
    intro i
    have hdec : u (q i.castSucc) + u (rev (q i.succ)) =
        (u (q i.castSucc) - R (q i.castSucc)) +
        (R (q i.castSucc) - R (q i.succ)) +
        (u (rev (q i.succ)) + R (q i.succ)) := by abel
    have hnsq : ‖u (q i.castSucc) + u (rev (q i.succ))‖ ^ 2 ≤
        3 * (pairErr rev u R (q i.castSucc) +
          ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2 + pairErr rev u R (q i.succ)) := by
      rw [hdec]
      have h1 := norm_add3_sq_le (u (q i.castSucc) - R (q i.castSucc))
        (R (q i.castSucc) - R (q i.succ)) (u (rev (q i.succ)) + R (q i.succ))
      rw [norm_sub_rev (R (q i.castSucc)) (R (q i.succ))] at h1
      unfold pairErr
      nlinarith [sq_nonneg ‖u (rev (q i.castSucc)) + R (q i.castSucc)‖,
        sq_nonneg ‖u (q i.succ) - R (q i.succ)‖]
    have htot_le : pairErr rev u R (q i.castSucc) + ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2 +
        pairErr rev u R (q i.succ) ≤ 2 * chainCost rev u R v q := by
      have h1 := hsum_err i.castSucc
      have h2 := hsum_err i.succ
      have h3 := hsum_step i
      unfold chainCost
      have h0 : 0 ≤ ‖u v - R (q 0)‖ ^ 2 := sq_nonneg _
      have h4 : 0 ≤ ∑ j : Fin L, ‖R (q j.succ) - R (q j.castSucc)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hn1 : ‖u (q i.castSucc) + u (rev (q i.succ))‖ ≤ 1 := by
      have : ‖u (q i.castSucc) + u (rev (q i.succ))‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (u (q i.castSucc) + u (rev (q i.succ)))]
    have hp := hpair (q i.castSucc) (rev (q i.succ)) hn1
    have ha := hanti (q i.succ)
    have hmul := mul_le_mul_of_nonneg_left hnsq hC
    linarith
  -- Telescope ∑_{i : Fin L} (b (q i.castSucc) - b (q i.succ)) = b (q 0) - b (q (Fin.last L))
  have htele : (∑ i : Fin L, (b (q i.castSucc) - b (q i.succ))) =
      b (q 0) - b (q (Fin.last L)) := by
    clear hstep0 hstepi h0_le hsmall hsum_step hsum_err hpair hanti hC
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun k => q k.castSucc)
      have hlast : (Fin.last L).succ = Fin.last (L + 1) := by ext; simp
      have hzero : (0 : Fin (L + 1)).castSucc = (0 : Fin (L + 2)) := rfl
      have hstep_eq : ∀ i : Fin L, i.succ.castSucc = i.castSucc.succ := fun i => by ext; simp
      simp_rw [hstep_eq] at hsub
      rw [hzero] at hsub
      rw [hlast]
      linarith
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstepi i
  rw [htele] at hsum_i
  -- Bound the RHS sums cleanly
  have hcast_le : (∑ i : Fin L, pairErr rev u R (q i.castSucc)) ≤
      ∑ i : Fin (L + 1), pairErr rev u R (q i) := by
    rw [Fin.sum_univ_castSucc]
    linarith [pairErr_nonneg rev u R (q (Fin.last L))]
  have hsucc_le : (∑ i : Fin L, pairErr rev u R (q i.succ)) ≤
      ∑ i : Fin (L + 1), pairErr rev u R (q i) := by
    rw [Fin.sum_univ_succ]
    linarith [pairErr_nonneg rev u R (q 0)]
  have hsum_rhs : (∑ i : Fin L, 3 * C_pair * (pairErr rev u R (q i.castSucc) +
      ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2 + pairErr rev u R (q i.succ))) ≤
      3 * C_pair * ((∑ i : Fin L, ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2) +
        2 * (∑ i : Fin (L + 1), pairErr rev u R (q i))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have herr0_le := hsum_err 0
  have hnonneg0 : 0 ≤ ‖u v - R (q 0)‖ ^ 2 := sq_nonneg _
  have hnonnegS : 0 ≤ ∑ i : Fin L, ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnonnegE : 0 ≤ ∑ i : Fin (L + 1), pairErr rev u R (q i) :=
    Finset.sum_nonneg fun _ _ => pairErr_nonneg rev u R _
  unfold chainCost
  have hstep_comb : b v - b (q (Fin.last L)) ≤
      2 * C_pair * (‖u v - R (q 0)‖ ^ 2 + pairErr rev u R (q 0)) +
      3 * C_pair * ((∑ i : Fin L, ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2) +
        2 * (∑ i : Fin (L + 1), pairErr rev u R (q i))) := by linarith
  -- Notice coeff of pairErr(q 0) + 6 * sum pairErr could be 8 if we add blindly!
  -- Tighter: pairErr (q 0) + ∑ i, pairErr (q i.succ) = ∑ i, pairErr (q i) EXACTLY!
  have hexact_e : pairErr rev u R (q 0) + (∑ i : Fin L, pairErr rev u R (q i.succ)) =
      ∑ i : Fin (L + 1), pairErr rev u R (q i) :=
    (Fin.sum_univ_succ (fun i : Fin (L + 1) => pairErr rev u R (q i))).symm
  have hsum_rhs_tight : (∑ i : Fin L, 3 * C_pair * (pairErr rev u R (q i.castSucc) +
      ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2 + pairErr rev u R (q i.succ))) =
      3 * C_pair * ((∑ i : Fin L, pairErr rev u R (q i.castSucc)) +
        (∑ i : Fin L, ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2) +
        (∑ i : Fin L, pairErr rev u R (q i.succ))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfinal_le :
      2 * C_pair * (‖u v - R (q 0)‖ ^ 2 + pairErr rev u R (q 0)) +
      3 * C_pair * ((∑ i : Fin L, pairErr rev u R (q i.castSucc)) +
        (∑ i : Fin L, ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2) +
        (∑ i : Fin L, pairErr rev u R (q i.succ))) ≤
      6 * C_pair * (‖u v - R (q 0)‖ ^ 2 +
        (∑ i : Fin L, ‖R (q i.succ) - R (q i.castSucc)‖ ^ 2) +
        (∑ i : Fin (L + 1), pairErr rev u R (q i))) := by
    have h1 : 2 * pairErr rev u R (q 0) + 3 * (∑ i : Fin L, pairErr rev u R (q i.castSucc)) +
        3 * (∑ i : Fin L, pairErr rev u R (q i.succ)) ≤
        6 * (∑ i : Fin (L + 1), pairErr rev u R (q i)) := by
      have hp0 : 0 ≤ pairErr rev u R (q 0) := pairErr_nonneg rev u R _
      linarith
    nlinarith
  linarith

/-- Two-arc combination: given chains to `q` and `rev q` whose combined cost is ≤ `1/6`,
`b v ≤ 4 * C_pair * (cost₁ + cost₂)`. -/
theorem two_arc_bound {S E : Type} [NormedAddCommGroup E]
    (rev : S → S) (u R : S → E) (b : S → ℝ) {C_pair : ℝ} (hC : 0 ≤ C_pair)
    (hanti : ∀ x, 0 ≤ b x + b (rev x))
    (hpair : ∀ x y, ‖u x + u y‖ ≤ 1 → b x + b y ≤ C_pair * ‖u x + u y‖ ^ 2)
    {L : ℕ} (v q : S) (c1 c2 : Fin (L + 1) → S)
    (hend1 : c1 (Fin.last L) = q) (hend2 : c2 (Fin.last L) = rev q)
    (hsmall : chainCost rev u R v c1 + chainCost rev u R v c2 ≤ 1 / 6) :
    b v ≤ 4 * C_pair * (chainCost rev u R v c1 + chainCost rev u R v c2) := by
  have hc1_nn := chainCost_nonneg rev u R v c1
  have hc2_nn := chainCost_nonneg rev u R v c2
  have h1 := chain_telescope rev u R b hC hanti hpair v c1 (by linarith)
  have h2 := chain_telescope rev u R b hC hanti hpair v c2 (by linarith)
  rw [hend1] at h1
  rw [hend2] at h2
  -- Bound b q + b (rev q) ≤ 2 * C_pair * pairErr q ≤ 2 * C_pair * chainCost c1
  have heq_le : pairErr rev u R q ≤ chainCost rev u R v c1 := by
    unfold chainCost
    have hmem : pairErr rev u R (c1 (Fin.last L)) ≤ ∑ i : Fin (L + 1), pairErr rev u R (c1 i) :=
      Finset.single_le_sum (fun _ _ => pairErr_nonneg rev u R _) (Finset.mem_univ _)
    rw [hend1] at hmem
    have h0 : 0 ≤ ‖u v - R (c1 0)‖ ^ 2 := sq_nonneg _
    have hs : 0 ≤ ∑ i : Fin L, ‖R (c1 i.succ) - R (c1 i.castSucc)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hdec : u q + u (rev q) = (u q - R q) + (u (rev q) + R q) := by abel
  have hnsq : ‖u q + u (rev q)‖ ^ 2 ≤ 2 * pairErr rev u R q := by
    rw [hdec]
    simpa [pairErr] using norm_add_sq_le (u q - R q) (u (rev q) + R q)
  have hn1 : ‖u q + u (rev q)‖ ≤ 1 := by
    have : ‖u q + u (rev q)‖ ^ 2 ≤ 1 := by linarith
    nlinarith [norm_nonneg (u q + u (rev q))]
  have hbq : b q + b (rev q) ≤ 2 * C_pair * pairErr rev u R q := by
    have h1 := hpair q (rev q) hn1
    have h2 := mul_le_mul_of_nonneg_left hnsq hC
    linarith
  have hmul : 2 * C_pair * pairErr rev u R q ≤ 2 * C_pair * (chainCost rev u R v c1 + chainCost rev u R v c2) := by
    nlinarith
  linarith

/-- Dyadic partition geometric sum bound for `d ≥ 3`:
for `r = 2^{-J}`, `s_j = 2^j r`, `N_j = ⌈(2^j)^(1 + d/2)⌉`, and `0 ≤ η ≤ r^(d+2)`,
`∑_{j < J} (s_j^2 / N_j + N_j * s_j^(-d) * η) ≤ 12 * r^2`. -/
theorem dyadic_partition_bound {d : ℕ} (hd : 3 ≤ d) {J : ℕ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ ((2 : ℝ) ^ (-(J : ℤ))) ^ (d + 2)) :
    let r : ℝ := (2 : ℝ) ^ (-(J : ℤ))
    (∑ j ∈ Finset.range J,
      let s : ℝ := (2 : ℝ) ^ j * r
      let N : ℝ := (Nat.ceil (((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2)) : ℝ)
      s ^ 2 / N + N * s ^ (-(d : ℤ)) * η) ≤ 12 * r ^ 2 := by
  intro r
  have hr_pos : 0 < r := by positivity
  -- Bound each term by 3 * r^2 * (√2)⁻¹^j
  have hterm : ∀ j ∈ Finset.range J,
      let s : ℝ := (2 : ℝ) ^ j * r
      let N : ℝ := (Nat.ceil (((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2)) : ℝ)
      s ^ 2 / N + N * s ^ (-(d : ℤ)) * η ≤ 3 * r ^ 2 * ((√2)⁻¹) ^ j := by
    intro j _
    dsimp only
    set s : ℝ := (2 : ℝ) ^ j * r
    set A : ℝ := ((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2)
    set N : ℝ := (Nat.ceil A : ℝ)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hA_ge1 : 1 ≤ A := Real.one_le_rpow h2j_ge1 (by positivity)
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
    have hN_ge : A ≤ N := Nat.le_ceil A
    have hN_pos : 0 < N := lt_of_lt_of_le hA_pos hN_ge
    have hN_le : N ≤ 2 * A := by
      have hc : (Nat.ceil A : ℝ) < A + 1 := Nat.ceil_lt_add_one hA_pos.le
      linarith
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    -- Compare (2^j)^(1 - d/2) ≤ ((√2)⁻¹)^j
    have hdecay : ((2 : ℝ) ^ j) ^ ((1 : ℝ) - (d : ℝ) / 2) ≤ ((√2)⁻¹) ^ j := by
      have hexp : (1 : ℝ) - (d : ℝ) / 2 ≤ -(1 / 2 : ℝ) := by linarith
      have h1 := Real.rpow_le_rpow_of_exponent_le h2j_ge1 hexp
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (j : ℝ) * -(1 / 2 : ℝ) = (-(1 / 2 : ℝ)) * (j : ℝ) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      congr 1
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    -- Part 1: s^2 / N ≤ s^2 / A = r^2 * (2^j)^(1 - d/2)
    have hpart1 : s ^ 2 / N ≤ r ^ 2 * ((√2)⁻¹) ^ j := by
      have h1 : s ^ 2 / N ≤ s ^ 2 / A :=
        div_le_div_of_nonneg_left (sq_nonneg s) hA_pos hN_ge
      have h2 : s ^ 2 / A = r ^ 2 * ((2 : ℝ) ^ j) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
        unfold s A
        rw [mul_pow, show ((2 : ℝ) ^ j) ^ 2 = ((2 : ℝ) ^ j) ^ (2 : ℝ) by norm_cast]
        rw [mul_div_right_comm, ← Real.rpow_sub h2j_pos]
        ring_nf
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hdecay (sq_nonneg r))
    -- Part 2: N * s^(-d) * η ≤ 2 * r^2 * (2^j)^(1 - d/2)
    have hpart2 : N * s ^ (-(d : ℤ)) * η ≤ 2 * r ^ 2 * ((√2)⁻¹) ^ j := by
      have hs_pos : 0 < s := mul_pos h2j_pos hr_pos
      have hs_pow : s ^ (-(d : ℤ)) = ((2 : ℝ) ^ j) ^ (-(d : ℝ)) * r ^ (-(d : ℤ)) := by
        unfold s
        rw [mul_zpow, Real.rpow_neg h2j_pos.le, Real.rpow_natCast, zpow_neg, zpow_natCast]
      have hstep1 : N * s ^ (-(d : ℤ)) * η ≤ (2 * A) * s ^ (-(d : ℤ)) * r ^ (d + 2) := by
        have h1 := mul_le_mul_of_nonneg_right hN_le (zpow_nonneg hs_pos.le (-(d : ℤ)))
        exact mul_le_mul h1 hη hη0 (by positivity)
      have hstep2 : (2 * A) * s ^ (-(d : ℤ)) * r ^ (d + 2) =
          2 * r ^ 2 * ((2 : ℝ) ^ j) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
        rw [hs_pow]
        unfold A
        have hr_cancel : r ^ (-(d : ℤ)) * r ^ (d + 2) = r ^ 2 := by
          rw [zpow_neg, zpow_natCast, pow_add, inv_mul_cancel_left₀ (pow_ne_zero d hr_pos.ne')]
        have h2_comb : ((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ (-(d : ℝ)) =
            ((2 : ℝ) ^ j) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
          rw [← Real.rpow_add h2j_pos]
          congr 1; ring
        calc 2 * ((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2) *
              (((2 : ℝ) ^ j) ^ (-(d : ℝ)) * r ^ (-(d : ℤ))) * r ^ (d + 2)
            = 2 * (r ^ (-(d : ℤ)) * r ^ (d + 2)) *
              (((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ (-(d : ℝ))) := by ring
          _ = 2 * r ^ 2 * ((2 : ℝ) ^ j) ^ ((1 : ℝ) - (d : ℝ) / 2) := by rw [hr_cancel, h2_comb]
      rw [hstep2] at hstep1
      exact hstep1.trans (mul_le_mul_of_nonneg_left hdecay (by positivity))
    linarith
  have hsum := Finset.sum_le_sum hterm
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  -- Geometric series ∑_{j < J} ((√2)⁻¹)^j ≤ 1 / (1 - (√2)⁻¹) ≤ 4
  have hq_nonneg : 0 ≤ (√2)⁻¹ := by positivity
  have hq_lt1 : (√2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hgeom : (∑ j ∈ Finset.range J, ((√2)⁻¹) ^ j) ≤ 1 / (1 - (√2)⁻¹) := by
    have hden : 0 < 1 - (√2)⁻¹ := by linarith
    rw [le_div_iff₀ hden]
    have htele : ∀ n : ℕ, (∑ j ∈ Finset.range n, ((√2)⁻¹) ^ j) * (1 - (√2)⁻¹) = 1 - ((√2)⁻¹) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    rw [htele J]
    linarith [pow_nonneg hq_nonneg J]
  have hfour : 1 / (1 - (√2)⁻¹) ≤ 4 := by
    have hden : 0 < 1 - (√2)⁻¹ := by linarith
    rw [div_le_iff₀ hden]
    -- Need 1 ≤ 4 * (1 - (√2)⁻¹) ↔ (√2)⁻¹ ≤ 3/4 ↔ 4/3 ≤ √2 ↔ 16/9 ≤ 2
    have hsq : (4 / 3 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hinv : (√2)⁻¹ ≤ 3 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    linarith
  have hle4 : (∑ j ∈ Finset.range J, ((√2)⁻¹) ^ j) ≤ 4 := hgeom.trans hfour
  have hmul := mul_le_mul_of_nonneg_left hle4 (show 0 ≤ 3 * r ^ 2 by positivity)
  linarith

/-- Probabilistic selection: on a probability space, if `∫ F ≤ B`, then `∃ q, F q ≤ B`. -/
theorem exists_le_of_integral_le {S : Type} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {F : S → ℝ} {B : ℝ}
    (hF : Integrable F μ) (hint : (∫ q, F q ∂μ) ≤ B) : ∃ q : S, F q ≤ B := by
  by_contra h
  push Not at h
  have hlt : B < ∫ q, F q ∂μ := by
    have hne : (μ {q : S | B < F q}) ≠ 0 := by
      have : {q : S | B < F q} = univ := Set.eq_univ_of_forall h
      rw [this, measure_univ]
      exact one_ne_zero
    have hle : ∀ q, B ≤ F q := fun q => (h q).le
    have hsub : 0 < ∫ q, (F q - B) ∂μ := by
      by_contra h0
      push Not at h0
      have hnn : ∀ q, 0 ≤ F q - B := fun q => sub_nonneg.mpr (hle q)
      have heq : (∫ q, (F q - B) ∂μ) = 0 := le_antisymm h0 (integral_nonneg hnn)
      have hae := (integral_eq_zero_iff_of_nonneg hnn (hF.sub (integrable_const B))).mp heq
      have hall : ∀ᵐ q ∂μ, F q = B := hae.mono fun q hq => sub_eq_zero.mp hq
      have hemp : ∀ᵐ q ∂μ, False := hall.mono fun q hq => (h q).ne' hq
      have hz : μ univ = 0 := by simpa using ae_iff.mp hemp
      rw [measure_univ] at hz
      exact one_ne_zero hz
    rw [integral_sub hF (integrable_const B), integral_const, probReal_univ, one_smul] at hsub
    linarith
  linarith

/-- Final dyadic scaling step of Lemma `chainangular`:
if for every `J ≥ J₀` with `η ≤ (2^{-J})^(d+2)` we have `m ≤ K * (2^{-J})^2`,
and `0 ≤ m ≤ 1`, `0 ≤ η`, then `m^((d+2)/2) ≤ C_d * η` for an explicit constant `C_d`. -/
theorem chainangular_scaling {d : ℕ} (hd : 3 ≤ d) {K m η : ℝ} {J0 : ℕ}
    (hK : 0 < K) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hη0 : 0 ≤ η)
    (hdyadic : ∀ J : ℕ, J0 ≤ J → η ≤ ((2 : ℝ) ^ (-(J : ℤ))) ^ (d + 2) →
      m ≤ K * ((2 : ℝ) ^ (-(J : ℤ))) ^ 2) :
    m ^ (((d : ℝ) + 2) / 2) ≤ max ((2 : ℝ) ^ ((J0 : ℤ) * (d + 2))) ((4 * K) ^ (((d : ℝ) + 2) / 2)) * η := by
  set r0 : ℝ := (2 : ℝ) ^ (-(J0 : ℤ))
  have hr0_pos : 0 < r0 := by positivity
  set C := max ((2 : ℝ) ^ ((J0 : ℤ) * (d + 2))) ((4 * K) ^ (((d : ℝ) + 2) / 2))
  have hC_ge1 : (2 : ℝ) ^ ((J0 : ℤ) * (d + 2)) ≤ C := le_max_left _ _
  have hC_ge2 : (4 * K) ^ (((d : ℝ) + 2) / 2) ≤ C := le_max_right _ _
  have hp_pos : (0 : ℝ) < ((d : ℝ) + 2) / 2 := by positivity
  by_cases hzero : η = 0
  · subst hzero
    -- Let J → ∞: m ≤ K * (2^{-J})^2 → 0, so m = 0
    have hm_zero : m = 0 := by
      by_contra hne
      have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hne)
      have htend : Tendsto (fun n : ℕ => K * ((2 : ℝ) ^ (-(n : ℤ))) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((1 / 4 : ℝ) ^ n)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 := h1.const_mul K
        rw [mul_zero] at h2
        refine h2.congr fun n => ?_
        congr 1
        rw [zpow_neg, zpow_natCast, inv_pow, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
          inv_pow, ← pow_mul, ← pow_mul, mul_comm]
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) m hm_pos
      have hJ := hdyadic (max J0 N) (le_max_left _ _) (by positivity)
      have hlt := (Real.dist_eq _ _ ▸ hN (max J0 N) (le_max_right _ _))
      have hpos_val : 0 ≤ K * ((2 : ℝ) ^ (-((max J0 N : ℕ) : ℤ))) ^ 2 := by positivity
      rw [sub_zero, abs_of_nonneg hpos_val] at hlt
      linarith
    rw [hm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hzero)
    by_cases hbig : r0 ^ (d + 2) ≤ η
    · have h1 : m ^ (((d : ℝ) + 2) / 2) ≤ 1 := Real.rpow_le_one hm0 hm1 hp_pos.le
      have h2 : 1 ≤ (2 : ℝ) ^ ((J0 : ℤ) * (d + 2)) * η := by
        have hinv : ((2 : ℝ) ^ ((J0 : ℤ) * (d + 2))) * r0 ^ (d + 2) = 1 := by
          unfold r0
          rw [← zpow_natCast ((2 : ℝ) ^ (-(J0 : ℤ))), ← zpow_mul, ← zpow_add₀ (by norm_num)]
          have : ((J0 : ℤ) * (d + 2)) + (-(J0 : ℤ)) * ((d + 2 : ℕ) : ℤ) = 0 := by push_cast; ring
          rw [this, zpow_zero]
        have := mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ (2 : ℝ) ^ ((J0 : ℤ) * (d + 2)))
        linarith
      have h3 : (2 : ℝ) ^ ((J0 : ℤ) * (d + 2)) * η ≤ C * η :=
        mul_le_mul_of_nonneg_right hC_ge1 hη_pos.le
      linarith
    · push Not at hbig
      -- Find largest J ≥ J0 with η ≤ (2^{-J})^(d+2); then (2^{-(J+1)})^(d+2) < η
      have hexists : ∃ J : ℕ, J0 ≤ J ∧ η ≤ ((2 : ℝ) ^ (-(J : ℤ))) ^ (d + 2) ∧
          ((2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ))) ^ (d + 2) < η := by
        have htend : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-(n : ℤ))) ^ (d + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (d + 2)) ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
              (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
          refine h1.congr fun n => ?_
          rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) η hη_pos
        have hlt_N : ((2 : ℝ) ^ (-((max J0 N : ℕ) : ℤ))) ^ (d + 2) < η := by
          have := hN (max J0 N) (le_max_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact this
        -- Well-ordering: let K_min be the least k such that (2^{-(J0 + k)})^(d+2) < η
        have hne_set : ∃ k : ℕ, ((2 : ℝ) ^ (-((J0 + k : ℕ) : ℤ))) ^ (d + 2) < η :=
          ⟨max J0 N - J0, by
            have : J0 + (max J0 N - J0) = max J0 N := Nat.add_sub_cancel' (le_max_left _ _)
            rwa [this]⟩
        classical
        let k := Nat.find hne_set
        have hk_lt : ((2 : ℝ) ^ (-((J0 + k : ℕ) : ℤ))) ^ (d + 2) < η := Nat.find_spec hne_set
        have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, add_zero] at hk_lt
          exact lt_asymm hbig hk_lt
        refine ⟨J0 + (k - 1), by omega, ?_, ?_⟩
        · have hnot := Nat.find_min hne_set (show k - 1 < k by omega)
          push Not at hnot
          exact hnot
        · have : J0 + (k - 1) + 1 = J0 + k := by omega
          rwa [this]
      obtain ⟨J, hJ0, hJ_ge, hJ_lt⟩ := hexists
      have hm_le := hdyadic J hJ0 hJ_ge
      set r := (2 : ℝ) ^ (-(J : ℤ))
      have hr_pos : 0 < r := by positivity
      have hr_half : (r / 2) ^ (d + 2) < η := by
        have hrew : (2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ)) = r / 2 := by
          unfold r
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one, div_eq_mul_inv]
        rwa [← hrew]
      have hm_le' : m ≤ (4 * K) * (r / 2) ^ 2 := by
        calc m ≤ K * r ^ 2 := hm_le
          _ = (4 * K) * (r / 2) ^ 2 := by ring
      have hpow := Real.rpow_le_rpow hm0 hm_le' hp_pos.le
      rw [Real.mul_rpow (by positivity) (sq_nonneg (r / 2))] at hpow
      have hrpow : ((r / 2) ^ 2) ^ (((d : ℝ) + 2) / 2) = (r / 2) ^ (d + 2) := by
        rw [← Real.rpow_natCast (r / 2) 2, ← Real.rpow_mul (by positivity)]
        have : ((2 : ℕ) : ℝ) * (((d : ℝ) + 2) / 2) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      rw [hrpow] at hpow
      calc m ^ (((d : ℝ) + 2) / 2)
          ≤ (4 * K) ^ (((d : ℝ) + 2) / 2) * (r / 2) ^ (d + 2) := hpow
        _ ≤ (4 * K) ^ (((d : ℝ) + 2) / 2) * η :=
            mul_le_mul_of_nonneg_left hr_half.le (by positivity)
        _ ≤ C * η := mul_le_mul_of_nonneg_right hC_ge2 hη_pos.le

/-- Concrete non-vacuous witness: `d = 3`, `J = 2`, `η = (1/4)^5`, checking `dyadic_partition_bound`. -/
theorem witness_dyadic_d3 :
    let r : ℝ := (2 : ℝ) ^ (-(2 : ℤ))
    (∑ j ∈ Finset.range 2,
      let s : ℝ := (2 : ℝ) ^ j * r
      let N : ℝ := (Nat.ceil (((2 : ℝ) ^ j) ^ ((1 : ℝ) + (3 : ℝ) / 2)) : ℝ)
      s ^ 2 / N + N * s ^ (-(3 : ℤ)) * r ^ 5) ≤ 12 * r ^ 2 :=
  dyadic_partition_bound (d := 3) (by omega) (J := 2) (by positivity) le_rfl

end ChainAngular
end MarkedFibres
