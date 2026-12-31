-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Determinant
public import MarkedFibres.Unfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive determinant gap from a local spread estimate -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory
namespace Focal

variable {d : ℕ} {V : Type} [MeasurableSpace V] {μ : Measure V}
  {i : Fin d} {k : ℝ}

def spread (τ D : Fin d → ℝ) (i : Fin d) : ℝ :=
  min 1 (τ i.rev - τ i) ^ 2 + (D i - 1)^2

theorem spread_nonneg (τ D : Fin d → ℝ) (i : Fin d) : 0 ≤ spread τ D i := by
  unfold spread
  positivity

/-- The constants are uniform on the whole speed interval. The lower bound
on D is needed here only for positivity. -/
theorem spread_bound {τ D : Fin d → ℝ} (hi : i < i.rev) (hτ : Monotone τ)
    (hk : 1 ≤ k) (hD : ∀ j, 0 < D j) (hu : D i ≤ k) :
    spread τ D i ≤ (9*k) * (paired 1 τ + (∑ j, entropy (D j)) / 2) := by
  have hlog := log_cosh_square (sub_nonneg.mpr (hτ hi.le))
  have hext := extreme 1 τ i hi
  simp only [part, one_mul] at hext
  have hm : (min 1 (τ i.rev - τ i))^2 ≤ 9 * paired 1 τ := by
    linarith [sq_nonneg (min 1 (τ i.rev - τ i))]
  have hpos : 0 ≤ paired 1 τ := Finset.sum_nonneg (fun j _ => part_nonneg _ _ j)
  have hse : entropy (D i) ≤ ∑ j, entropy (D j) :=
    Finset.single_le_sum (fun j _ => entropy_nonneg (hD j)) (Finset.mem_univ i)
  have hp : 0 ≤ k := by linarith
  unfold spread
  linarith only [hm, speed_square hk (hD i) hu, mul_le_mul_of_nonneg_left hse hp,
    mul_nonneg hp (entropy_nonneg (hD i)), mul_nonneg (sub_nonneg.mpr hk) hpos]

namespace CrossingData
variable (A : CrossingData μ d 1)

def defect (i : Fin d) (v : V) := spread (A.τ v) (A.D v) i

variable [IsProbabilityMeasure μ]

theorem mean_defect (hi : i < i.rev) (hk : 1 ≤ k)
    (hτ : ∀ᵐ v ∂μ, Monotone (A.τ v)) (hu : ∀ᵐ v ∂μ, A.D v i ≤ k)
    (hint : Integrable (A.defect i) μ) :
    (∫ v, A.defect i v ∂μ) ≤ (9*k) * ∫ v, log (A.m v) ∂μ := by
  have h : A.defect i ≤ᵐ[μ] (fun v => 9*k *
      (paired 1 (A.τ v) + (∑ j, entropy (A.D v j)) / 2)) := by
    filter_upwards [A.positive, hτ, hu] with v hD ht hv
    exact spread_bound hi ht hk hD hv
  have h0 : Integrable (fun v => paired 1 (A.τ v) + (∑ j, entropy (A.D v j)) / 2) μ :=
    A.pair_cost.add (A.losses.div_const _)
  have hb := integral_mono_ae hint (h0.const_mul _) h
  rw [integral_const_mul, integral_add A.pair_cost (A.losses.div_const _), integral_div] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left A.before_jensen (by linarith))

theorem gap_of_mean (hi : i < i.rev) (hk : 1 ≤ k)
    (hτ : ∀ᵐ v ∂μ, Monotone (A.τ v)) (hu : ∀ᵐ v ∂μ, A.D v i ≤ k)
    (hint : Integrable (A.defect i) μ) {a : ℝ} (ha : 0 < a)
    (gap : a ≤ ∫ v, A.defect i v ∂μ) :
    a / (9*k) ≤ (∫ v, log (A.m v) ∂μ) ∧
      1 < exp (a/(9*k)) ∧ exp (a/(9*k)) ≤ ∫ v, A.m v ∂μ := by
  have hk' : 0 < 9*k := by linarith
  have hl : a / (9*k) ≤ ∫ v, log (A.m v) ∂μ :=
    (div_le_iff₀ hk').mpr (by rw [mul_comm]; exact gap.trans (A.mean_defect hi hk hτ hu hint))
  exact ⟨hl, one_lt_exp_iff.mpr (div_pos ha hk'),
    (exp_le_exp.mpr hl).trans (exp_mean_log A.minimum_int A.log_int A.pos)⟩

/-- The lifted integral is represented by the symmetric deck-count kernel.
The local lower bound is a separate geometric obligation. -/
theorem gap_of_local (hi : i < i.rev) (hk : 1 ≤ k)
    (hτ : ∀ᵐ v ∂μ, Monotone (A.τ v)) (hu : ∀ᵐ v ∂μ, A.D v i ≤ k)
    (hint : Integrable (A.defect i) μ)
    (W : V → V → ℝ) (hs : ∀ v w, W v w = W w v)
    (he : Integrable (Function.uncurry (fun v w => W v w * A.defect i w)) (μ.prod μ))
    {b U : ℝ} (hb : 0 < b) (hU : 0 < U)
    (hl : ∀ v, b ≤ ∫ w, W v w * A.defect i w ∂μ)
    (hv : ∀ v, (∫ w, W v w ∂μ) ≤ U) :
    b / U / (9*k) ≤ (∫ v, log (A.m v) ∂μ) ∧
      1 < exp (b/U/(9*k)) ∧ exp (b/U/(9*k)) ≤ ∫ v, A.m v ∂μ := by
  apply A.gap_of_mean hi hk hτ hu hint (div_pos hb hU)
  exact positive_mean μ W (A.defect i) hU
    (Eventually.of_forall (fun v => spread_nonneg _ _ _)) hint hs he hl hv

end CrossingData
end Focal

end MarkedFibres
