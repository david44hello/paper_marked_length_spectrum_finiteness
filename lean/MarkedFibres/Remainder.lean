-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Covers
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact remainder in spectral coordinates -/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory

def entropy (x : ℝ) : ℝ := x - 1 - log x

theorem entropy_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ entropy x :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hx)

theorem entropy_zero {x : ℝ} (hx : 0 < x) : entropy x = 0 ↔ x = 1 := by
  constructor
  · intro h
    by_contra hn
    exact (sub_pos.mpr (log_lt_sub_one_of_pos hx hn)).ne' h
  rintro rfl
  simp [entropy]

theorem entropy_sqrt {x : ℝ} (hx : 0 < x) : (√x - 1)^2 ≤ entropy x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at h
  unfold entropy
  linarith [sq_sqrt hx.le]

namespace Spectral
variable {d : ℕ}

/-- The trace of Z - I - log Z in terms of its eigenvalues. -/
def loss (z : Fin d → ℝ) : ℝ := ∑ i, entropy (z i)

def balance (z : Fin d → ℝ) : ℝ := ∑ i, (1 - z i)

theorem loss_nonneg {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) : 0 ≤ loss z :=
  Finset.sum_nonneg fun i _ => entropy_nonneg (hz i)

theorem loss_zero {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) : loss z = 0 ↔ ∀ i, z i = 1 := by
  rw [loss, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => entropy_nonneg (hz i))]
  simp [entropy_zero (hz _)]

theorem hs_bound {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) :
    (∑ i, (√(z i)-1)^2) ≤ loss z :=
  Finset.sum_le_sum fun i _ => entropy_sqrt (hz i)

theorem pointwise {L : ℝ} {z : Fin d → ℝ}
    (hl : 0 < L) (hz : ∀ i, 0 < z i) (hdet : L^2 * ∏ i, z i = 1) :
    2*(L-1) = 2*entropy L + loss z + balance z := by
  have hp : 0 < ∏ i, z i := Finset.prod_pos fun i _ => hz i
  have h := congrArg Real.log hdet
  rw [log_mul (pow_pos hl _).ne' hp.ne', log_pow, log_prod (fun i _ => (hz i).ne'),
    log_one, Nat.cast_ofNat] at h
  have hh : loss z + balance z = -(∑ i, log (z i)) := by
    rw [loss, balance, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold entropy; ring
  unfold entropy
  linarith only [hh, h]

variable {V : Type} [MeasurableSpace V] {μ : Measure V}

/-- L is the weighted determinant, z the eigenvalues of Z, and q the
curvature remainder. The integrated trace equality is an explicit premise
of the deduction, separate from the determinant relation. -/
structure Data (μ : Measure V) (d : ℕ) where
  L : V → ℝ
  z : V → Fin d → ℝ
  q : V → ℝ
  pos : ∀ v, 0 < L v
  eigen_pos : ∀ v i, 0 < z v i
  det : ∀ v, (L v)^2 * ∏ i, z v i = 1
  curvature : ∀ v, 0 ≤ q v
  integrable_l : Integrable (fun v => entropy (L v)) μ
  integrable_z : Integrable (fun v => loss (z v)) μ
  integrable_b : Integrable (fun v => balance (z v)) μ
  integrable_q : Integrable q μ

namespace Data
variable (A : Data μ d)

def TraceIdentity : Prop := (∫ v, balance (A.z v) ∂μ) = ∫ v, A.q v ∂μ

def deficit : ℝ := ∫ v, A.L v - 1 ∂μ

theorem exact_remainder (ht : A.TraceIdentity) :
    2*A.deficit = 2 * (∫ v, entropy (A.L v) ∂μ) + (∫ v, loss (A.z v) ∂μ) +
      ∫ v, A.q v ∂μ := by
  have hi := A.integrable_l.const_mul 2
  have h := integral_congr_ae (μ := μ) (Eventually.of_forall
    (fun v => pointwise (A.pos v) (A.eigen_pos v) (A.det v)))
  have his : Integrable (fun v => 2 * entropy (A.L v) + loss (A.z v)) μ := hi.add A.integrable_z
  rw [integral_const_mul, integral_add his A.integrable_b,
      integral_add hi A.integrable_z, integral_const_mul] at h
  rw [← show (∫ v, balance (A.z v) ∂μ) = ∫ v, A.q v ∂μ from ht]
  exact h

theorem remainder_bounds (ht : A.TraceIdentity) :
    0 ≤ A.deficit ∧ (∫ v, A.q v ∂μ) ≤ 2*A.deficit ∧
    (∫ v, loss (A.z v) ∂μ) ≤ 2*A.deficit := by
  have hl : 0 ≤ ∫ v, entropy (A.L v) ∂μ := integral_nonneg fun v => entropy_nonneg (A.pos v)
  have hz : 0 ≤ ∫ v, loss (A.z v) ∂μ := integral_nonneg fun v => loss_nonneg (A.eigen_pos v)
  have hq : 0 ≤ ∫ v, A.q v ∂μ := integral_nonneg A.curvature
  have he := A.exact_remainder ht
  exact ⟨by linarith, by linarith, by linarith⟩

theorem zero_ae (ht : A.TraceIdentity) (hd : A.deficit = 0) :
    (∀ᵐ v ∂μ, A.q v = 0) ∧ (∀ᵐ v ∂μ, ∀ i, A.z v i = 1) := by
  obtain ⟨_, hq, hz⟩ := A.remainder_bounds ht
  rw [hd, mul_zero] at hq hz
  have hqp : 0 ≤ ∫ v, A.q v ∂μ := integral_nonneg A.curvature
  have hzp : 0 ≤ ∫ v, loss (A.z v) ∂μ := integral_nonneg fun v => loss_nonneg (A.eigen_pos v)
  have h1 := (integral_eq_zero_iff_of_nonneg A.curvature A.integrable_q).mp (le_antisymm hq hqp)
  have h2 := (integral_eq_zero_iff_of_nonneg
    (f := fun v => loss (A.z v)) (fun v => loss_nonneg (A.eigen_pos v)) A.integrable_z).mp
      (le_antisymm hz hzp)
  exact ⟨h1, h2.mono fun v hv => (loss_zero (A.eigen_pos v)).mp hv⟩

theorem cost_zero [TopologicalSpace V] [μ.IsOpenPosMeasure] (ht : A.TraceIdentity)
    (hd : A.deficit = 0) (hc : Continuous A.q) : ∀ v, A.q v = 0 := by
  have he : A.q =ᵐ[μ] fun _ => 0 := (A.zero_ae ht hd).1
  exact congrFun (Measure.eq_of_ae_eq he hc continuous_const)

end Data
end Spectral

end MarkedFibres
