-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Symplectic
public import MarkedFibres.Equality
public import MarkedFibres.FocalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integral determinant comparison from a moving family of Jacobi fields -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace
open Energy MeasureTheory
namespace Focal

variable {n : ℕ} {V : Type} [MeasurableSpace V] [TopologicalSpace V]
  [BorelSpace V] [CompactSpace V] {μ : Measure V} [IsProbabilityMeasure μ] {α : ℝ}

/-- Input at a direction where all the ordered times have derivatives.
C(t) is the vertical matrix in an orthonormal frame. W consists of
orthonormal bases of the kernel blocks, concatenated. -/
structure AtDirection (α : ℝ) (C : ℝ → Mat n) (τ D : Fin n → ℝ) where
  F : Family (Vec n) n α
  W : Mat n
  time : F.time = τ
  moving : F.Moving W D
  basis : ∀ i j, F.time i = F.time j →
    ⟪column W i,column W j⟫ = if i = j then 1 else 0
  columns : ∀ t, frame F.V t = C t * W

namespace AtDirection
variable {C : ℝ → Mat n} {τ D : Fin n → ℝ} (A : AtDirection α C τ D)

include A in
theorem speed_pos (i : Fin n) : 0 < D i := by
  obtain ⟨k,hk,⟨hfirst⟩⟩ := A.moving.first i
  have hker : Inertia.KernelAtZero (fun s => A.moving.Q (s,A.moving.root k s)) (column A.W i) := by
    intro z
    change A.moving.Q (0,A.moving.root k 0) (column A.W i) z = 0
    rw [A.moving.roots k, hk]
    exact A.moving.variation.kernel i z
  have hh := hfirst.diagonal hker (A.moving.variation.along rfl hk)
  change -⟪column A.W i,column A.W i⟫ +
    D k * ⟪A.F.V i (A.F.time i), A.F.V i (A.F.time i)⟫ = 0 at hh
  rw [A.moving.variation.same hk, A.basis i i rfl, ite_eq_left rfl,
    real_inner_self_eq_norm_sq] at hh
  exact pos_of_mul_pos_left (by linarith : 0 < D i * ‖A.F.V i (A.F.time i)‖^2) (sq_nonneg _)

include A in
theorem bound_all (ha : 0 < α) (t : ℝ) : bound D τ α t ≤ |(C t).det| := by
  rw [← A.time]
  exact (A.moving.determinant ha A.speed_pos A.basis C A.columns).2 t

end AtDirection

/-- The family input, before the pointwise and integral deductions.
There is no determinant inequality or speed normalization among the fields. -/
structure Data (μ : Measure V) (n : ℕ) (α : ℝ) where
  C : V → ℝ → Mat n
  τ : V → Fin n → ℝ
  D : V → Fin n → ℝ
  m : V → ℝ
  regular : ∀ᵐ v ∂μ, Nonempty (AtDirection α (C v) (τ v) (D v))
  attained : ∀ᵐ v ∂μ, ∃ t : ℝ, m v = |(C v t).det|
  orbit : ∀ i, Orbit μ (fun v => τ v i) (fun v => D v i)
  speeds : ∀ i, Integrable (fun v => D v i) μ
  errors : ∀ i, Integrable (fun v => entropy (D v i)) μ
  pair_cost : Integrable (fun v => paired α (τ v)) μ
  minimum_int : Integrable m μ
  log_int : Integrable (fun v => log (m v)) μ
  coeff_int : Integrable (fun v => coeff (D v)) μ
  log_coeff : Integrable (fun v => log (coeff (D v))) μ

namespace Data
variable (A : Data μ n α)

omit [BorelSpace V] [CompactSpace V] [IsProbabilityMeasure μ] in
theorem all_times (ha : 0 < α) :
    ∀ᵐ v ∂μ, ∀ t : ℝ, bound (A.D v) (A.τ v) α t ≤ |(A.C v t).det| := by
  filter_upwards [A.regular] with v hv
  obtain ⟨B⟩ := hv
  exact B.bound_all ha

def crossings (ha : 0 < α) : CrossingData μ n α where
  D := A.D
  τ := A.τ
  m := A.m
  positive := by
    filter_upwards [A.regular] with v hv
    obtain ⟨B⟩ := hv
    exact B.speed_pos
  minimum := by
    filter_upwards [A.all_times ha, A.attained] with v hb hv
    obtain ⟨t, ht⟩ := hv
    exact ⟨t, (hb t).trans_eq ht.symm⟩
  normalized := fun i => (A.orbit i).mean_one (A.speeds i)
  speeds := A.speeds
  errors := A.errors
  pair_cost := A.pair_cost
  minimum_int := A.minimum_int
  log_int := A.log_int
  coeff_int := A.coeff_int
  log_coeff := A.log_coeff

theorem determinant (ha : 0 < α) :
    (∀ᵐ v ∂μ, ∀ t : ℝ, bound (A.D v) (A.τ v) α t ≤ |(A.C v t).det|) ∧
    1 ≤ (∫ v, coeff (A.D v) ∂μ) ∧
    (∫ v, coeff (A.D v) ∂μ) ≤ (∫ v, A.m v ∂μ) ∧
    (∫ v, paired α (A.τ v) ∂μ) + (∑ i, ∫ v, entropy (A.D v i) ∂μ) / 2 ≤
      log (∫ v, A.m v ∂μ) ∧
    ((∫ v, coeff (A.D v) ∂μ) = 1 ↔ ∀ᵐ v ∂μ, ∀ i, A.D v i = 1) := by
  let B := A.crossings ha
  exact ⟨A.all_times ha, B.integral_bounds.1, B.integral_bounds.2, B.quantitative,
    B.coefficient_equality⟩

end Data
end Focal

end MarkedFibres
