-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Remainder
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairing the ordered focal times, including multiplicities -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

namespace Focal
variable {d : ℕ}

theorem pair (a b : ℝ) :
    2 * log (cosh ((a-b)/2)) ≤ log (cosh a) + log (cosh b) := by
  have ht := cosh_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2) = a-b by ring, cosh_sub] at ht
  have hu := one_le_cosh (a+b)
  rw [cosh_add] at hu
  have hb : cosh ((a-b)/2)^2 ≤ cosh a*cosh b := by
    linarith only [hu, ht, cosh_sq_sub_sinh_sq ((a-b)/2)]
  have h := log_le_log (pow_pos (cosh_pos _) 2) hb
  rw [log_pow, log_mul (cosh_pos _).ne' (cosh_pos _).ne', Nat.cast_ofNat] at h
  exact h

/-- Log cost for the pair counted once at each end, zero at a middle index. -/
def part (α : ℝ) (τ : Fin d → ℝ) (i : Fin d) : ℝ :=
  log (cosh (α * (τ i.rev - τ i) / 2))

def paired (α : ℝ) (τ : Fin d → ℝ) := ∑ i, part α τ i

theorem part_nonneg (α : ℝ) (τ : Fin d → ℝ) (i : Fin d) : 0 ≤ part α τ i :=
  log_nonneg (one_le_cosh _)

theorem part_rev (α : ℝ) (τ : Fin d → ℝ) (i : Fin d) : part α τ i.rev = part α τ i := by
  simp only [part, Fin.rev_rev]
  rw [show α*(τ i - τ i.rev)/2 = -(α*(τ i.rev-τ i)/2) by ring, cosh_neg]

theorem rev_sum (f : Fin d → ℝ) : (∑ i : Fin d, f i.rev) = ∑ i, f i := Equiv.sum_comp Fin.revPerm f

/-- The lower-half index set in zero-based notation is i < reverse(i). -/
theorem paired_half (α : ℝ) (τ : Fin d → ℝ) :
    paired α τ = 2 * ∑ i : Fin d with i < i.rev, part α τ i := by
  let f := fun i : Fin d => if i < i.rev then part α τ i else 0
  have he (i : Fin d) : part α τ i = f i + f i.rev := by
    rcases lt_trichotomy i i.rev with h | h | h
    · simp [f, h, not_lt_of_ge h.le]
    · have hz : part α τ i = 0 := by simp [part, ← h]
      rw [← h]
      simp [f, hz]
    · simp [f, h, not_lt_of_ge h.le, part_rev]
  unfold paired
  rw [Finset.sum_filter, two_mul, Finset.sum_congr rfl (fun i _ => he i),
    Finset.sum_add_distrib, rev_sum]

theorem pair_sum (α t : ℝ) (τ : Fin d → ℝ) :
    paired α τ ≤ ∑ i, log (cosh (α*(t-τ i))) := by
  let f (i : Fin d) := log (cosh (α*(t-τ i)))
  have h (i : Fin d) : 2 * part α τ i ≤ f i + f i.rev := by
    have hh := pair (α*(t-τ i)) (α*(t-τ i.rev))
    rw [show α*(t-τ i) - α*(t-τ i.rev) = α*(τ i.rev-τ i) by ring] at hh
    exact hh
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, rev_sum] at hh
  change (∑ i, part α τ i) ≤ ∑ i, f i
  linarith

theorem extreme (α : ℝ) (τ : Fin d → ℝ) (i : Fin d) (hi : i < i.rev) :
    2 * part α τ i ≤ paired α τ := by
  rw [paired_half]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := part α τ) (fun j _ => part_nonneg _ _ j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) (by norm_num)

theorem log_cosh_square {s : ℝ} (hs : 0 ≤ s) :
    (min 1 s)^2 / 9 ≤ log (cosh (s/2)) := by
  let t := min 1 s
  have ht : 0 ≤ t := le_min zero_le_one hs
  have h1 : t ≤ 1 := min_le_left _ _
  have hx : 0 ≤ t^2/8 := by positivity
  have hu : t^2 ≤ 1 := by nlinarith
  have h2 : t^2/9 ≤ 2*(t^2/8)/(t^2/8+2) := by
    rw [le_div_iff₀ (by positivity : 0 < t^2/8+2)]
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
  have h3 : 1 + t^2/8 ≤ cosh (s/2) := by
    have hh : cosh (t/2) ≤ cosh (s/2) := by
      rw [cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ t / 2), abs_of_nonneg (by positivity : 0 ≤ s / 2)]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h4 := cosh_two_mul (t/4)
    rw [show 2*(t/4) = t/2 by ring] at h4
    have h5 := self_le_sinh_iff.mpr (show 0 ≤ t/4 by positivity)
    nlinarith [cosh_sq_sub_sinh_sq (t/4)]
  exact h2.trans ((le_log_one_add_of_nonneg hx).trans (log_le_log (by positivity) h3))

theorem speed_square {k x : ℝ} (hk : 1 ≤ k) (hx : 0 < x) (hu : x ≤ k) :
    (x-1)^2 ≤ (4*k) * entropy x := by
  have h1 : (√x + 1)^2 ≤ 4*k := by nlinarith [sq_sqrt hx.le, sq_nonneg (√x-1)]
  calc
    (x-1)^2 = ((√x-1)*(√x+1))^2 := by
      rw [show (√x-1)*(√x+1) = x-1 by nlinarith [sq_sqrt hx.le]]
    _ ≤ (4*k) * entropy x := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul h1 (entropy_sqrt hx) (sq_nonneg _) (by linarith)

def coeff (D : Fin d → ℝ) := ∏ i, (√(D i))⁻¹

def bound (D τ : Fin d → ℝ) (α t : ℝ) :=
  ∏ i, ((√(D i))⁻¹ * cosh (α*(t-τ i)))

theorem coeff_pos {D : Fin d → ℝ} (h : ∀ i, 0 < D i) : 0 < coeff D :=
  Finset.prod_pos (fun i _ => inv_pos.mpr (sqrt_pos.mpr (h i)))

theorem coeff_le (α t : ℝ) (D τ : Fin d → ℝ) : coeff D ≤ bound D τ α t := by
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    le_mul_of_one_le_right (by positivity) (one_le_cosh _))

theorem coeff_log {D : Fin d → ℝ} (h : ∀ i, 0 < D i) :
    2 * log (coeff D) = (∑ i, entropy (D i)) + ∑ i, (1-D i) := by
  rw [coeff, log_prod (fun i _ => (inv_pos.mpr (sqrt_pos.mpr (h i))).ne'),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [log_inv, log_sqrt (h i).le, entropy]
  ring

theorem log_bound {D τ : Fin d → ℝ} {m α t : ℝ}
    (h : ∀ i, 0 < D i) (hb : bound D τ α t ≤ m) :
    log (coeff D) + paired α τ ≤ log m := by
  have hpos := coeff_pos h
  have he : bound D τ α t = coeff D * ∏ i, cosh (α*(t-τ i)) := Finset.prod_mul_distrib
  have hp : 0 < ∏ i, cosh (α*(t-τ i)) := Finset.prod_pos fun i _ => cosh_pos _
  rw [he] at hb
  have hl := log_le_log (mul_pos hpos hp) hb
  rw [log_mul hpos.ne' hp.ne', log_prod (fun i _ => (cosh_pos _).ne')] at hl
  exact (add_le_add_right (pair_sum α t τ) _).trans hl

end Focal

end MarkedFibres
