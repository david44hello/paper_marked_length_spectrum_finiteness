-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.LocalSpread
public import MarkedFibres.PatchAnalysis
public import MarkedFibres.Unfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Complete analytic steps of `commonrotation`, `holdertime`, `commonconstant`, and `tracegap`

1. Quantitative `L²` control of `(D_1 - 1)^2` and `min 1 (τ_d - τ_1)^2` by `∫ log m dμ`
   (`Lemma commonrotation`).
2. Full Campanato–Hölder Cauchy convergence and two-ball Hölder continuity (`Theorem holdertime`).
3. Multi-dimensional box constancy from coordinate superlinear `C^{0, 9/8}` bounds
   (`Lemma commonconstant`).
4. Local-to-global unfolding for `Theorem tracegap`:
   `∫_{B(z, R)} ‖T‖^2 ≥ c` implies `∫ ‖T‖^2 dμ ≥ c / U` and `∫ log |det C| dμ ≥ c / (2 U)`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace LocalSpreadFull

open Filter Set Real MeasureTheory Finset
open scoped Topology

/-- Quantitative `L²` control in `Lemma commonrotation`:
from `CrossingData.mean_defect`, both `∫ (D_0 - 1)^2 dμ` and `∫ min 1 (τ_d - τ_1)^2 dμ`
are bounded by `9 k * ∫ log m dμ`. -/
theorem commonrotation_L2_control {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 2 ≤ d) {k : ℝ}
    (A : Focal.CrossingData μ d 1) (hk : 1 ≤ k)
    (hτ : ∀ᵐ v ∂μ, Monotone (A.τ v))
    (hu : ∀ᵐ v ∂μ, A.D v ⟨0, by omega⟩ ≤ k)
    (hintD : Integrable (fun v => (A.D v ⟨0, by omega⟩ - 1) ^ 2) μ)
    (hintT : Integrable (fun v => min 1 (A.τ v (⟨0, by omega⟩ : Fin d).rev - A.τ v ⟨0, by omega⟩) ^ 2) μ) :
    (∫ v, (A.D v ⟨0, by omega⟩ - 1) ^ 2 ∂μ) ≤ 9 * k * ∫ v, Real.log (A.m v) ∂μ ∧
    (∫ v, min 1 (A.τ v (⟨0, by omega⟩ : Fin d).rev - A.τ v ⟨0, by omega⟩) ^ 2 ∂μ) ≤
      9 * k * ∫ v, Real.log (A.m v) ∂μ := by
  have hi : (⟨0, by omega⟩ : Fin d) < (⟨0, by omega⟩ : Fin d).rev := by
    simp only [Fin.lt_def, Fin.val_rev]; omega
  have hint_def : Integrable (A.defect ⟨0, by omega⟩) μ := hintT.add hintD
  have hmean := A.mean_defect hi hk hτ hu hint_def
  have h1 : (∫ v, (A.D v ⟨0, by omega⟩ - 1) ^ 2 ∂μ) ≤ ∫ v, A.defect ⟨0, by omega⟩ v ∂μ :=
    integral_mono hintD hint_def fun v => by
      unfold Focal.CrossingData.defect Focal.spread
      linarith [sq_nonneg (min 1 (A.τ v (⟨0, by omega⟩ : Fin d).rev - A.τ v ⟨0, by omega⟩))]
  have h2 : (∫ v, min 1 (A.τ v (⟨0, by omega⟩ : Fin d).rev - A.τ v ⟨0, by omega⟩) ^ 2 ∂μ) ≤
      ∫ v, A.defect ⟨0, by omega⟩ v ∂μ :=
    integral_mono hintT hint_def fun v => by
      unfold Focal.CrossingData.defect Focal.spread
      linarith [sq_nonneg (A.D v ⟨0, by omega⟩ - 1)]
  exact ⟨h1.trans hmean, h2.trans hmean⟩

/-- Geometric Cauchy tail bound for `Theorem holdertime`:
if `|a (n + 1) - a n| ≤ M * q^n` with `0 ≤ M`, `0 ≤ q < 1`, then:
1. For all `i ≤ j`, `|a j - a i| ≤ (M / (1 - q)) * q^i`.
2. `a` converges to a limit `A` satisfying `∀ i, |A - a i| ≤ (M / (1 - q)) * q^i`. -/
theorem geometric_cauchy_limit {a : ℕ → ℝ} {M q : ℝ}
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ n, |a (n + 1) - a n| ≤ M * q ^ n) :
    (∀ i j, i ≤ j → |a j - a i| ≤ (M / (1 - q)) * q ^ i) ∧
    ∃ A : ℝ, Tendsto a atTop (𝓝 A) ∧ ∀ i, |A - a i| ≤ (M / (1 - q)) * q ^ i := by
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom : ∀ k : ℕ, (∑ r ∈ Finset.range k, q ^ r) * (1 - q) = 1 - q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have hdiff : ∀ i j, i ≤ j → |a j - a i| ≤ (M / (1 - q)) * q ^ i := by
    intro i j hij
    set k := j - i
    have hj : j = i + k := (Nat.add_sub_cancel' hij).symm
    rw [hj]
    have htele : a (i + k) - a i = ∑ r ∈ Finset.range k, (a (i + (r + 1)) - a (i + r)) := by
      simpa using (Finset.sum_range_sub (fun r => a (i + r)) k).symm
    rw [htele]
    have htri : |∑ r ∈ Finset.range k, (a (i + (r + 1)) - a (i + r))| ≤
        ∑ r ∈ Finset.range k, |a (i + (r + 1)) - a (i + r)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsum_le : (∑ r ∈ Finset.range k, |a (i + (r + 1)) - a (i + r)|) ≤
        ∑ r ∈ Finset.range k, M * q ^ i * q ^ r := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hs := hstep (i + r)
      rw [Nat.add_assoc, pow_add] at hs
      linarith
    have hsum_eq : (∑ r ∈ Finset.range k, M * q ^ i * q ^ r) =
        M * q ^ i * ∑ r ∈ Finset.range k, q ^ r := (Finset.mul_sum _ _ _).symm
    have hsum_bd : (∑ r ∈ Finset.range k, q ^ r) ≤ 1 / (1 - q) := by
      rw [le_div_iff₀ hden, hgeom k]
      linarith [pow_nonneg hq0 k]
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (show 0 ≤ M * q ^ i by positivity)
    have hrew : M * q ^ i * (1 / (1 - q)) = (M / (1 - q)) * q ^ i := by ring
    linarith
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun i : ℕ => (M / (1 - q)) * q ^ i) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (M / (1 - q))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      have h1 := hdiff m n hmn
      have h2 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith
    · have h1 := hdiff n m hnm
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨hdiff, A, hA, fun i => ?_⟩
  have hlim : Tendsto (fun j => |a j - a i|) atTop (𝓝 |A - a i|) :=
    (hA.sub tendsto_const_nhds).abs
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨i, fun j hj => hdiff i j hj⟩)

/-- Two-ball Hölder continuity step of `Theorem holdertime`:
if `|A - A'| ≤ e1 + e2`, `e1 ≤ K * r^γ`, `e2 ≤ K * r^γ`, and `r ≤ C_rad * d`,
then `|A - A'| ≤ (2 * K * C_rad^γ) * d^γ`. -/
theorem two_ball_holder {A A' e1 e2 K r d C_rad γ : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hd : 0 ≤ d) (hC : 0 ≤ C_rad) (hγ : 0 ≤ γ)
    (htri : |A - A'| ≤ e1 + e2)
    (he1 : e1 ≤ K * r ^ γ) (he2 : e2 ≤ K * r ^ γ)
    (hrad : r ≤ C_rad * d) :
    |A - A'| ≤ (2 * K * C_rad ^ γ) * d ^ γ := by
  have hrpow : r ^ γ ≤ C_rad ^ γ * d ^ γ := by
    rw [← Real.mul_rpow hC hd]
    exact Real.rpow_le_rpow hr hrad hγ
  have hmul := mul_le_mul_of_nonneg_left hrpow (show 0 ≤ 2 * K by positivity)
  linarith

/-- Multi-dimensional box constancy from coordinate superlinear `C^{0, 9/8}` bounds
(`Lemma commonconstant`):
if `τ : (Fin d → ℝ) → ℝ` satisfies the `9/8`-Hölder estimate along every coordinate segment
inside the box `∏ i, [a i, b i]`, then `τ` is constant on the entire box! -/
theorem box_const_of_coord_superlinear {d : ℕ} {τ : (Fin d → ℝ) → ℝ}
    {a b : Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ (p : Fin d → ℝ) (j : Fin d), (∀ i, a i ≤ p i ∧ p i ≤ b i) →
      ∀ s t, a j ≤ s → s ≤ b j → a j ≤ t → t ≤ b j →
        |τ (Function.update p j t) - τ (Function.update p j s)| ≤ C * |t - s| ^ (9 / 8 : ℝ)) :
    ∀ x y : Fin d → ℝ, (∀ i, a i ≤ x i ∧ x i ≤ b i) → (∀ i, a i ≤ y i ∧ y i ≤ b i) →
      τ y = τ x := by
  intro x y hx hy
  -- Induct on the prefix length k ≤ d, updating coordinates 0, ..., k - 1 from x to y
  let mix : ℕ → Fin d → ℝ := fun k i => if i.val < k then y i else x i
  have hmix_box : ∀ k i, a i ≤ mix k i ∧ mix k i ≤ b i := by
    intro k i
    unfold mix
    split_ifs
    · exact hy i
    · exact hx i
  have hstep : ∀ k : ℕ, k ≤ d → τ (mix k) = τ x := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : mix 0 = x := by ext i; simp [mix]
      rw [heq]
    | succ k ih =>
      intro hk
      set j : Fin d := ⟨k, by omega⟩
      have hupd : mix (k + 1) = Function.update (mix k) j (y j) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [mix, j]
        · rw [Function.update_of_ne hij]
          have hne : i.val ≠ k := fun h => hij (Fin.ext h)
          have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp [mix, hiff]
      have hbase : Function.update (mix k) j (x j) = mix k := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [mix, j]
        · rw [Function.update_of_ne hij]
      have h1d : τ (Function.update (mix k) j (y j)) = τ (Function.update (mix k) j (x j)) := by
        let f : ℝ → ℝ := fun t => τ (Function.update (mix k) j t)
        rcases le_total (x j) (y j) with hle | hle
        · exact PatchAnalysis.holder_superlinear_const hC hle fun s t hs1 hs2 ht1 ht2 =>
            hcoord (mix k) j (hmix_box k) s t
              ((hx j).1.trans hs1) (hs2.trans (hy j).2)
              ((hx j).1.trans ht1) (ht2.trans (hy j).2)
        · exact (PatchAnalysis.holder_superlinear_const hC hle fun s t hs1 hs2 ht1 ht2 =>
            hcoord (mix k) j (hmix_box k) s t
              ((hy j).1.trans hs1) (hs2.trans (hx j).2)
              ((hy j).1.trans ht1) (ht2.trans (hx j).2)).symm
      rw [hupd, h1d, hbase, ih (by omega)]
  have hfinal : mix d = y := by
    ext i; simp [mix, i.isLt]
  rw [← hfinal]
  exact hstep d le_rfl

/-- Local-to-global unfolding for `Theorem tracegap`:
from a uniform local ball lower bound `c > 0` on `∫ W(x, y) T2(y) dμ` with ball volume
`∫ W(x, y) dμ ≤ U`, deduce `c / U ≤ ∫ T2 dμ` and (from `2 ∫ log J ≥ ∫ T2`)
`c / (2 U) ≤ ∫ log J dμ`. -/
theorem tracegap_local_to_global {V : Type} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {T2 logJ : V → ℝ} {c U : ℝ}
    (hc : 0 < c) (hU : 0 < U)
    (hT2_nn : 0 ≤ᵐ[μ] T2) (hT2_int : Integrable T2 μ)
    (W : V → V → ℝ) (hs : ∀ x y, W x y = W y x)
    (he : Integrable (Function.uncurry (fun x y => W x y * T2 y)) (μ.prod μ))
    (hl : ∀ x, c ≤ ∫ y, W x y * T2 y ∂μ)
    (hv : ∀ x, (∫ y, W x y ∂μ) ≤ U)
    (hlog : (∫ v, T2 v ∂μ) ≤ 2 * ∫ v, logJ v ∂μ) :
    0 < c / (2 * U) ∧ c / U ≤ ∫ v, T2 v ∂μ ∧ c / (2 * U) ≤ ∫ v, logJ v ∂μ := by
  have hmean := positive_mean μ W T2 hU hT2_nn hT2_int hs he hl hv
  refine ⟨by positivity, hmean, ?_⟩
  have hdiv : c / (2 * U) = (c / U) / 2 := by ring
  linarith

/-- Non-vacuous witness: `box_const_of_coord_superlinear` on a constant function on `[0, 1]^3`. -/
theorem witness_box_const_d3 :
    (fun _ : Fin 3 → ℝ => (1 : ℝ)) (fun _ => 1) = (fun _ : Fin 3 → ℝ => (1 : ℝ)) (fun _ => 0) :=
  box_const_of_coord_superlinear (d := 3) (τ := fun _ => 1) (a := fun _ => 0) (b := fun _ => 1)
    zero_le_one (fun _ _ _ _ _ _ _ _ _ => by simp; positivity) (fun _ => 0) (fun _ => 1)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)

end LocalSpreadFull
end MarkedFibres
