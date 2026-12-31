-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Determinant
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Definite patch in ambient dimension four (Theorem `definite`)

Proves the three analytic pillars of Section 10:
1. The four-dimensional Euler density bound `-3/4 ≤ E ≤ 12` for `sec ∈ [-2, -1]`.
2. The sharp radial flux constant `52/27` at `r = log 2` (`cosh r = 5/4`).
3. The 3-eigenvalue indefinite sign bound `U + (52/27) |det T| ≤ 2(1 - √det(I - T^2))`,
   yielding `∫ ∏ c_i ≤ 1` and rigidity via Theorem `det`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace Definite

open Filter Set Real MeasureTheory Finset
open scoped Topology

/-- Four-dimensional Euler density bound: from self-dual / anti-self-dual eigenvalues
`a, g : Fin 3 → ℝ` with `tr A = tr G = 3 u`, `a_i + g_j ∈ [2, 4]`, and
`0 ≤ dHS2 ≤ 3/4`, we have `-3/4 ≤ E ≤ 12` and hence `|E| ≤ 12`. -/
theorem euler_density_bounds {a g : Fin 3 → ℝ} {u dHS2 : ℝ}
    (ha : (∑ i : Fin 3, a i) = 3 * u) (hg : (∑ j : Fin 3, g j) = 3 * u)
    (hpinch : ∀ i j : Fin 3, 2 ≤ a i + g j ∧ a i + g j ≤ 4)
    (hd0 : 0 ≤ dHS2) (hd1 : dHS2 ≤ 3 / 4) :
    let E := ((∑ i : Fin 3, a i ^ 2) + (∑ j : Fin 3, g j ^ 2)) / 2 - dHS2;
    -3 / 4 ≤ E ∧ E ≤ 12 ∧ |E| ≤ 12 := by
  intro E
  have hpair : ∀ i j : Fin 3, (a i + g j) ^ 2 ≤ 4 * (a i + g j) := by
    intro i j
    obtain ⟨hlo, hhi⟩ := hpinch i j
    nlinarith
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, (a i + g j) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, 4 * (a i + g j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hlhs : (∑ i : Fin 3, ∑ j : Fin 3, (a i + g j) ^ 2) =
      3 * (∑ i : Fin 3, a i ^ 2) + 3 * (∑ j : Fin 3, g j ^ 2) + 18 * u ^ 2 := by
    simp only [Fin.sum_univ_three] at ha hg ⊢
    linear_combination 2 * (g 0 + g 1 + g 2) * ha + 6 * u * hg
  have hrhs : (∑ i : Fin 3, ∑ j : Fin 3, 4 * (a i + g j)) = 72 * u := by
    simp only [Fin.sum_univ_three] at ha hg ⊢
    linarith
  have hsq : 0 ≤ (∑ i : Fin 3, a i ^ 2) + (∑ j : Fin 3, g j ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hlo : -3 / 4 ≤ E := by
    dsimp only [E]
    linarith
  have hhi : E ≤ 12 := by
    dsimp only [E]
    nlinarith [sq_nonneg (u - 2)]
  exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith, hhi⟩⟩

/-- Exact evaluation `∫_0^r sinh^3 s ds = (cosh r - 1)^2 (cosh r + 2) / 3`. -/
theorem integral_sinh_cube (r : ℝ) :
    (∫ s in (0 : ℝ)..r, Real.sinh s ^ 3) = (Real.cosh r - 1) ^ 2 * (Real.cosh r + 2) / 3 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun t => (Real.cosh t - 1) ^ 2 * (Real.cosh t + 2) / 3) (Real.sinh s ^ 3) s := by
    intro s _
    have hc := Real.hasDerivAt_cosh s
    have h1 : HasDerivAt (fun t => (Real.cosh t - 1) ^ 2)
        (2 * (Real.cosh s - 1) * Real.sinh s) s := by
      have hp := (hc.sub_const 1).pow 2
      have hfn : (fun t => (Real.cosh t - 1) ^ 2) = (fun x => Real.cosh x - 1) ^ 2 := rfl
      rw [hfn]
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun t => Real.cosh t + 2) (Real.sinh s) s := hc.add_const 2
    have h3 : HasDerivAt (fun t => (Real.cosh t - 1) ^ 2 * (Real.cosh t + 2) / 3)
        (((2 * (Real.cosh s - 1) * Real.sinh s) * (Real.cosh s + 2) +
          (Real.cosh s - 1) ^ 2 * Real.sinh s) / 3) s :=
      (h1.mul h2).div_const 3
    have hcs := Real.cosh_sq_sub_sinh_sq s
    have hval : ((2 * (Real.cosh s - 1) * Real.sinh s) * (Real.cosh s + 2) +
        (Real.cosh s - 1) ^ 2 * Real.sinh s) / 3 = Real.sinh s ^ 3 := by
      linear_combination (Real.sinh s) * hcs
    rwa [hval] at h3
  have hint : IntervalIntegrable (fun s => Real.sinh s ^ 3) volume 0 r :=
    (Real.continuous_sinh.pow 3).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.cosh_zero]

/-- Sharp radial flux constant `52/27` attained at `r = log 2` (`cosh r = 5/4`). -/
theorem radial_flux_bound {r : ℝ} (hr : 0 < r) (_hcosh : Real.cosh r ≤ 2) :
    12 * ((∫ s in (0 : ℝ)..r, Real.sinh s ^ 3) / Real.sinh r ^ 3) *
      min 1 ((2 - Real.cosh r) / Real.sinh r) ≤ 52 / 27 := by
  rw [integral_sinh_cube]
  set z := Real.cosh r
  set sh := Real.sinh r
  have hsh_pos : 0 < sh := Real.sinh_pos_iff.mpr hr
  have hcs : z ^ 2 - sh ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hz_gt : 1 < z := Real.one_lt_cosh.mpr hr.ne'
  have hratio_nonneg : 0 ≤ (z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3 := by positivity
  by_cases hz : z ≤ 5 / 4
  · have hmin : min 1 ((2 - z) / sh) ≤ 1 := min_le_left _ _
    have hstep : 12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3) * min 1 ((2 - z) / sh) ≤
        12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3) := by
      simpa using mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3))
    refine hstep.trans ?_
    rw [show 12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3) =
        4 * (z - 1) ^ 2 * (z + 2) / sh ^ 3 by ring]
    rw [div_le_iff₀ (pow_pos hsh_pos 3)]
    have hsq_le : (27 * (4 * (z - 1) ^ 2 * (z + 2))) ^ 2 ≤ (52 * sh ^ 3) ^ 2 := by
      have hsh2 : sh ^ 2 = z ^ 2 - 1 := by linarith
      have hsh6 : (sh ^ 3) ^ 2 = (z - 1) ^ 3 * (z + 1) ^ 3 := by
        calc (sh ^ 3) ^ 2 = (sh ^ 2) ^ 3 := by ring
          _ = (z ^ 2 - 1) ^ 3 := by rw [hsh2]
          _ = (z - 1) ^ 3 * (z + 1) ^ 3 := by ring
      have hfactor : (52 * sh ^ 3) ^ 2 - (27 * (4 * (z - 1) ^ 2 * (z + 2))) ^ 2 =
          16 * (z - 1) ^ 3 * (5 - 4 * z) * (140 * z ^ 2 + 595 * z + 617) := by
        calc (52 * sh ^ 3) ^ 2 - (27 * (4 * (z - 1) ^ 2 * (z + 2))) ^ 2
            = 2704 * (sh ^ 3) ^ 2 - 11664 * (z - 1) ^ 4 * (z + 2) ^ 2 := by ring
          _ = 2704 * ((z - 1) ^ 3 * (z + 1) ^ 3) - 11664 * (z - 1) ^ 4 * (z + 2) ^ 2 := by
              rw [hsh6]
          _ = 16 * (z - 1) ^ 3 * (5 - 4 * z) * (140 * z ^ 2 + 595 * z + 617) := by ring
      have h5z : 0 ≤ 5 - 4 * z := by linarith
      have hz1_pos : 0 ≤ (z - 1) ^ 3 := by positivity
      have hquad_pos : 0 ≤ 140 * z ^ 2 + 595 * z + 617 := by positivity
      have hprod_nn : 0 ≤ 16 * (z - 1) ^ 3 * (5 - 4 * z) * (140 * z ^ 2 + 595 * z + 617) := by
        positivity
      linarith
    have hnonneg1 : 0 ≤ 27 * (4 * (z - 1) ^ 2 * (z + 2)) := by positivity
    have hnonneg2 : 0 ≤ 52 * sh ^ 3 := by positivity
    have hlin : 27 * (4 * (z - 1) ^ 2 * (z + 2)) ≤ 52 * sh ^ 3 := by nlinarith
    linarith
  · push Not at hz
    have hmin : min 1 ((2 - z) / sh) ≤ (2 - z) / sh := min_le_right _ _
    have hstep : 12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3) * min 1 ((2 - z) / sh) ≤
        12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3) * ((2 - z) / sh) :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    refine hstep.trans ?_
    have hsh2 : sh ^ 2 = (z - 1) * (z + 1) := by nlinarith
    have hsh4 : sh ^ 4 = (z - 1) ^ 2 * (z + 1) ^ 2 := by
      calc sh ^ 4 = (sh ^ 2) ^ 2 := by ring
        _ = ((z - 1) * (z + 1)) ^ 2 := by rw [hsh2]
        _ = (z - 1) ^ 2 * (z + 1) ^ 2 := by ring
    have hz1_ne : z - 1 ≠ 0 := by linarith
    have hzp_pos : 0 < z + 1 := by linarith
    have hsimpl : 12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3) * ((2 - z) / sh) =
        4 * (4 - z ^ 2) / (z + 1) ^ 2 := by
      have hsh_ne : sh ≠ 0 := hsh_pos.ne'
      have h1 : 12 * ((z - 1) ^ 2 * (z + 2) / 3 / sh ^ 3) * ((2 - z) / sh) =
          4 * (z - 1) ^ 2 * (4 - z ^ 2) / sh ^ 4 := by
        field_simp
        ring
      rw [h1, hsh4]
      field_simp
    rw [hsimpl, div_le_iff₀ (pow_pos hzp_pos 2)]
    have hfac : 52 / 27 * (z + 1) ^ 2 - 4 * (4 - z ^ 2) =
        4 / 27 * (4 * z - 5) * (10 * z + 19) := by ring
    nlinarith

/-- Core three-eigenvalue algebraic inequality for `a, b, c ∈ [0, 1)`. -/
theorem three_eig_nonneg_case {a b c k01 k02 k12 : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (hc0 : 0 ≤ c) (_hc1 : c < 1)
    (hk01 : -2 ≤ k01 ∧ k01 ≤ -1) (hk02 : -2 ≤ k02 ∧ k02 ≤ -1) (hk12 : -2 ≤ k12 ∧ k12 ≤ -1) :
    -(k01 * (a * b) + k02 * (a * (-c)) + k12 * (b * (-c))) + (52 / 27 : ℝ) * |a * b * (-c)| ≤
      2 * (1 - √((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2))) := by
  have habs : |a * b * (-c)| = a * b * c := by
    rw [show a * b * (-c) = -(a * b * c) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs]
  have hU : -(k01 * (a * b) + k02 * (a * (-c)) + k12 * (b * (-c))) ≤
      2 * a * b - c * (a + b) := by
    nlinarith [mul_nonneg ha0 hb0, mul_nonneg ha0 hc0, mul_nonneg hb0 hc0]
  have hdrop : -c * (a + b) + (52 / 27 : ℝ) * (a * b * c) ≤ 0 := by
    have h1 : 2 * a * b ≤ a + b := by nlinarith
    have h2 : (52 / 27 : ℝ) * (a * b) ≤ a + b := by nlinarith [mul_nonneg ha0 hb0]
    nlinarith
  have hprod_le : (1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) ≤ (1 - a * b) ^ 2 := by
    have h1 : (1 - a ^ 2) * (1 - b ^ 2) ≤ (1 - a * b) ^ 2 := by
      nlinarith [sq_nonneg (a - b)]
    have h2 : 0 ≤ (1 - a ^ 2) * (1 - b ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
    have h3 : 1 - c ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsqrt : √((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2)) ≤ 1 - a * b := by
    rw [Real.sqrt_le_left (by nlinarith)]
    exact hprod_le
  linarith

/-- Indefinite 3-eigenvalue bound: if `r : Fin 3 → ℝ` has `|r_i| < 1` and is neither
strictly positive nor strictly negative, then for any symmetric curvature bounds
`K i j ∈ [-2, -1]` (for `i < j`), `U + (52/27) |r₀ r₁ r₂| ≤ 2(1 - √∏(1 - r_i^2))`. -/
theorem indefinite_pointwise_bound {r : Fin 3 → ℝ} {k01 k02 k12 : ℝ}
    (hr : ∀ i, |r i| < 1)
    (hnotpos : ¬ ∀ i, 0 < r i) (hnotneg : ¬ ∀ i, r i < 0)
    (hk01 : -2 ≤ k01 ∧ k01 ≤ -1) (hk02 : -2 ≤ k02 ∧ k02 ≤ -1) (hk12 : -2 ≤ k12 ∧ k12 ≤ -1) :
    -(k01 * (r 0 * r 1) + k02 * (r 0 * r 2) + k12 * (r 1 * r 2)) +
      (52 / 27 : ℝ) * |r 0 * r 1 * r 2| ≤
      2 * (1 - √((1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2))) := by
  have h0 := abs_lt.mp (hr 0)
  have h1 := abs_lt.mp (hr 1)
  have h2 := abs_lt.mp (hr 2)
  rcases le_total 0 (r 0) with s0 | s0 <;> rcases le_total 0 (r 1) with s1 | s1 <;>
    rcases le_total 0 (r 2) with s2 | s2
  · -- all ≥ 0; since not all > 0, one is 0
    have hzero : r 0 = 0 ∨ r 1 = 0 ∨ r 2 = 0 := by
      by_contra h
      push Not at h
      exact hnotpos fun i => by fin_cases i <;> exact lt_of_le_of_ne (by assumption) (Ne.symm (by tauto))
    rcases hzero with hz | hz | hz
    · have := three_eig_nonneg_case s1 h1.2 s2 h2.2 (show 0 ≤ -r 0 by linarith) (by linarith)
        hk12 hk01 hk02
      simpa [hz, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using this
    · have := three_eig_nonneg_case s0 h0.2 s2 h2.2 (show 0 ≤ -r 1 by linarith) (by linarith)
        hk02 hk01 hk12
      simpa [hz, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using this
    · have := three_eig_nonneg_case s0 h0.2 s1 h1.2 (show 0 ≤ -r 2 by linarith) (by linarith)
        hk01 hk02 hk12
      simpa [hz, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using this
  · -- r0 ≥ 0, r1 ≥ 0, r2 ≤ 0
    have := three_eig_nonneg_case s0 h0.2 s1 h1.2 (show 0 ≤ -r 2 by linarith) (by linarith)
      hk01 hk02 hk12
    simpa [neg_neg] using this
  · -- r0 ≥ 0, r1 ≤ 0, r2 ≥ 0
    have := three_eig_nonneg_case s0 h0.2 s2 h2.2 (show 0 ≤ -r 1 by linarith) (by linarith)
      hk02 hk01 hk12
    have hrew1 : r 0 * r 2 * (- -r 1) = r 0 * r 1 * r 2 := by ring
    have hrew2 : (1 - r 0 ^ 2) * (1 - r 2 ^ 2) * (1 - (-r 1) ^ 2) =
        (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
    rw [hrew1, hrew2] at this
    linarith
  · -- r0 ≥ 0, r1 ≤ 0, r2 ≤ 0 (negate all: -r1 ≥ 0, -r2 ≥ 0, r0 ≥ 0)
    have := three_eig_nonneg_case (show 0 ≤ -r 1 by linarith) (by linarith)
      (show 0 ≤ -r 2 by linarith) (by linarith) s0 h0.2 hk12 hk01 hk02
    have hrew1 : |(-r 1) * (-r 2) * -r 0| = |r 0 * r 1 * r 2| := by
      rw [show (-r 1) * (-r 2) * -r 0 = -(r 0 * r 1 * r 2) by ring, abs_neg]
    have hrew2 : (1 - (-r 1) ^ 2) * (1 - (-r 2) ^ 2) * (1 - r 0 ^ 2) =
        (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
    rw [hrew1, hrew2] at this
    linarith
  · -- r0 ≤ 0, r1 ≥ 0, r2 ≥ 0
    have := three_eig_nonneg_case s1 h1.2 s2 h2.2 (show 0 ≤ -r 0 by linarith) (by linarith)
      hk12 hk01 hk02
    have hrew1 : r 1 * r 2 * (- -r 0) = r 0 * r 1 * r 2 := by ring
    have hrew2 : (1 - r 1 ^ 2) * (1 - r 2 ^ 2) * (1 - (-r 0) ^ 2) =
        (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
    rw [hrew1, hrew2] at this
    linarith
  · -- r0 ≤ 0, r1 ≥ 0, r2 ≤ 0 (negate: -r0, -r2 ≥ 0, r1 ≥ 0)
    have := three_eig_nonneg_case (show 0 ≤ -r 0 by linarith) (by linarith)
      (show 0 ≤ -r 2 by linarith) (by linarith) s1 h1.2 hk02 hk01 hk12
    have hrew1 : |(-r 0) * (-r 2) * -r 1| = |r 0 * r 1 * r 2| := by
      rw [show (-r 0) * (-r 2) * -r 1 = -(r 0 * r 1 * r 2) by ring, abs_neg]
    have hrew2 : (1 - (-r 0) ^ 2) * (1 - (-r 2) ^ 2) * (1 - r 1 ^ 2) =
        (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
    rw [hrew1, hrew2] at this
    linarith
  · -- r0 ≤ 0, r1 ≤ 0, r2 ≥ 0 (negate: -r0, -r1 ≥ 0, r2 ≥ 0)
    have := three_eig_nonneg_case (show 0 ≤ -r 0 by linarith) (by linarith)
      (show 0 ≤ -r 1 by linarith) (by linarith) s2 h2.2 hk01 hk02 hk12
    have hrew1 : |(-r 0) * (-r 1) * -r 2| = |r 0 * r 1 * r 2| := by
      rw [show (-r 0) * (-r 1) * -r 2 = -(r 0 * r 1 * r 2) by ring, abs_neg]
    have hrew2 : (1 - (-r 0) ^ 2) * (1 - (-r 1) ^ 2) * (1 - r 2 ^ 2) =
        (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
    rw [hrew1, hrew2] at this
    linarith
  · -- all ≤ 0; since not all < 0, one is 0
    have hzero : r 0 = 0 ∨ r 1 = 0 ∨ r 2 = 0 := by
      by_contra h
      push Not at h
      exact hnotneg fun i => by fin_cases i <;> exact lt_of_le_of_ne (by assumption) (by tauto)
    rcases hzero with hz | hz | hz
    · have := three_eig_nonneg_case (show 0 ≤ -r 1 by linarith) (by linarith)
        (show 0 ≤ -r 2 by linarith) (by linarith) (show 0 ≤ r 0 by linarith) (by linarith)
        hk12 hk01 hk02
      have hrew2 : (1 - (-r 1) ^ 2) * (1 - (-r 2) ^ 2) * (1 - r 0 ^ 2) =
          (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
      rw [hrew2] at this
      simp only [hz, mul_zero, abs_zero, neg_zero] at this ⊢
      ring_nf at this ⊢
      linarith
    · have := three_eig_nonneg_case (show 0 ≤ -r 0 by linarith) (by linarith)
        (show 0 ≤ -r 2 by linarith) (by linarith) (show 0 ≤ r 1 by linarith) (by linarith)
        hk02 hk01 hk12
      have hrew2 : (1 - (-r 0) ^ 2) * (1 - (-r 2) ^ 2) * (1 - r 1 ^ 2) =
          (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
      rw [hrew2] at this
      simp only [hz, mul_zero, abs_zero, neg_zero] at this ⊢
      ring_nf at this ⊢
      linarith
    · have := three_eig_nonneg_case (show 0 ≤ -r 0 by linarith) (by linarith)
        (show 0 ≤ -r 1 by linarith) (by linarith) (show 0 ≤ r 2 by linarith) (by linarith)
        hk01 hk02 hk12
      have hrew2 : (1 - (-r 0) ^ 2) * (1 - (-r 1) ^ 2) * (1 - r 2 ^ 2) =
          (1 - r 0 ^ 2) * (1 - r 1 ^ 2) * (1 - r 2 ^ 2) := by ring
      rw [hrew2] at this
      simp only [hz, mul_zero, abs_zero, neg_zero] at this ⊢
      ring_nf at this ⊢
      linarith

/-- Global deduction of Theorem `definite`: from the closed-form Stokes inequality
`2 ∫ (J - 1) ≤ ∫ J (U + (52/27) |det T|)` and nowhere-definite `T`, we obtain
`∫ ∏ c_i = 1`, which triggers equality in `Focal.CrossingData.coefficient_equality`. -/
theorem definite_forces_equality {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] (A : Focal.CrossingData μ 3 1)
    (J : V → ℝ) (r : V → Fin 3 → ℝ) (k01 k02 k12 : V → ℝ)
    (hJ : ∀ᵐ v ∂μ, 0 ≤ J v)
    (hr : ∀ᵐ v ∂μ, ∀ i, |r v i| < 1)
    (hnotpos : ∀ᵐ v ∂μ, ¬ ∀ i, 0 < r v i)
    (hnotneg : ∀ᵐ v ∂μ, ¬ ∀ i, r v i < 0)
    (hk01 : ∀ᵐ v ∂μ, -2 ≤ k01 v ∧ k01 v ≤ -1)
    (hk02 : ∀ᵐ v ∂μ, -2 ≤ k02 v ∧ k02 v ≤ -1)
    (hk12 : ∀ᵐ v ∂μ, -2 ≤ k12 v ∧ k12 v ≤ -1)
    (hgap : ∀ᵐ v ∂μ, Focal.coeff (A.D v) ≤
      J v * √((1 - r v 0 ^ 2) * (1 - r v 1 ^ 2) * (1 - r v 2 ^ 2)))
    (hintJ : Integrable J μ)
    (hintR : Integrable (fun v => J v *
      (-(k01 v * (r v 0 * r v 1) + k02 v * (r v 0 * r v 2) + k12 v * (r v 1 * r v 2)) +
        (52 / 27 : ℝ) * |r v 0 * r v 1 * r v 2|)) μ)
    (hstokes : 2 * (∫ v, (J v - 1) ∂μ) ≤
      ∫ v, J v *
        (-(k01 v * (r v 0 * r v 1) + k02 v * (r v 0 * r v 2) + k12 v * (r v 1 * r v 2)) +
          (52 / 27 : ℝ) * |r v 0 * r v 1 * r v 2|) ∂μ) :
    (∫ v, Focal.coeff (A.D v) ∂μ) = 1 ∧
    (∀ᵐ v ∂μ, ∀ i, A.D v i = 1) := by
  have hpt : (fun v => J v *
      (-(k01 v * (r v 0 * r v 1) + k02 v * (r v 0 * r v 2) + k12 v * (r v 1 * r v 2)) +
        (52 / 27 : ℝ) * |r v 0 * r v 1 * r v 2|)) ≤ᵐ[μ]
      fun v => 2 * (J v - Focal.coeff (A.D v)) := by
    filter_upwards [hJ, hr, hnotpos, hnotneg, hk01, hk02, hk12, hgap] with
      v hJv hrv hnp hnn h01 h02 h12 hgv
    have hb := indefinite_pointwise_bound hrv hnp hnn h01 h02 h12
    have hmul := mul_le_mul_of_nonneg_left hb hJv
    linarith
  have hint2 : Integrable (fun v => 2 * J v - 2 * Focal.coeff (A.D v)) μ :=
    (hintJ.const_mul 2).sub (A.coeff_int.const_mul 2)
  have hpt' : (fun v => J v *
      (-(k01 v * (r v 0 * r v 1) + k02 v * (r v 0 * r v 2) + k12 v * (r v 1 * r v 2)) +
        (52 / 27 : ℝ) * |r v 0 * r v 1 * r v 2|)) ≤ᵐ[μ]
      fun v => 2 * J v - 2 * Focal.coeff (A.D v) := by
    filter_upwards [hpt] with v hv
    linarith
  have hle := integral_mono_ae hintR hint2 hpt'
  rw [integral_sub (hintJ.const_mul 2) (A.coeff_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hle
  rw [integral_sub hintJ (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul] at hstokes
  have hupper : (∫ v, Focal.coeff (A.D v) ∂μ) ≤ 1 := by linarith
  have heq : (∫ v, Focal.coeff (A.D v) ∂μ) = 1 := le_antisymm hupper A.coefficient_mean
  exact ⟨heq, (A.coefficient_equality).mp heq⟩

/-- Non-vacuous witness: `r = log 2`, `cosh r = 5/4`, where the radial flux hits `52/27` sharply. -/
theorem radial_flux_sharp_at_log2 :
    12 * ((∫ s in (0 : ℝ)..Real.log 2, Real.sinh s ^ 3) / Real.sinh (Real.log 2) ^ 3) *
      min 1 ((2 - Real.cosh (Real.log 2)) / Real.sinh (Real.log 2)) = 52 / 27 := by
  rw [integral_sinh_cube]
  have hcosh : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsinh : Real.sinh (Real.log 2) = 3 / 4 := by
    rw [Real.sinh_eq, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hcosh, hsinh]
  norm_num

end Definite
end MarkedFibres
