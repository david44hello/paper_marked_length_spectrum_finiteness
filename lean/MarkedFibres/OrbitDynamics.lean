-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orbit dynamics, exact-remainder flow constancy, fan primitives, and block recovery

Proves four self-contained analytic/algebraic bridges:
1. Theorem `exactremainder` equality step: from `X T = I - T K T - C⁻ᵀ C⁻¹`,
   `C⁻ᵀ C⁻¹ = I - a^2 T^2`, and `T K T = a^2 T^2`, we obtain `X T = 0`.
2. Lemma `limitcommon` orbit `L²` shift inequality:
   `(∫_0^s f(t) dt)^2 ≤ s * ∫_0^s f(t)^2 dt` for `s ≥ 0`.
3. Lemma `fanprimitive` energy identity:
   if `U(0) = 0` and `U' = f`, then `U(r)^2 = 2 ∫_0^r f(t) U(t) dt`.
4. Lemma `ordinarymat` / `liftlocal` block-rotation recovery:
   from `B = T C`, `D = C Z`, `A = C⁻ᵀ + B Z`, submultiplicative norm bounds
   control `‖B‖`, `‖D‖`, and `‖A - C‖` simultaneously.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace OrbitDynamics

open Filter Set Real MeasureTheory Matrix
open scoped Topology

/-- Equality step of Theorem `exactremainder`:
from the simultaneous-flow equation `XT = 1 - T * K * T - C⁻¹ᵀ * C⁻¹`,
`C⁻¹ᵀ * C⁻¹ = 1 - a^2 • (T * T)`, and `T * K * T = a^2 • (T * T)`, we get `XT = 0`. -/
theorem exactremainder_flow_deriv_zero {d : ℕ} (a : ℝ)
    (XT T K C : Matrix (Fin d) (Fin d) ℝ)
    (hflow : XT = 1 - T * K * T - C⁻¹ᵀ * C⁻¹)
    (hZ : C⁻¹ᵀ * C⁻¹ = 1 - (a ^ 2) • (T * T))
    (hK : T * K * T = (a ^ 2) • (T * T)) :
    XT = 0 := by
  rw [hflow, hZ, hK]
  ext i j
  simp

/-- 1D Cauchy–Schwarz on `[0, s]` for `Lemma limitcommon` orbit shift bound:
for `s ≥ 0` and any `f : ℝ → ℝ` with `f` and `f^2` interval-integrable on `[0, s]`
(no continuity hypothesis),
`(∫ t in (0:ℝ)..s, f t)^2 ≤ s * ∫ t in (0:ℝ)..s, (f t)^2`. -/
theorem interval_cauchy_schwarz {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h1 : IntervalIntegrable f volume 0 s)
    (h2 : IntervalIntegrable (fun t => f t ^ 2) volume 0 s) :
    (∫ t in (0 : ℝ)..s, f t) ^ 2 ≤ s * ∫ t in (0 : ℝ)..s, f t ^ 2 := by
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * s + 2 * c * (∫ t in (0 : ℝ)..s, f t) +
      (∫ t in (0 : ℝ)..s, f t ^ 2) := by
    intro c
    have hnn : ∀ t ∈ Icc (0 : ℝ) s, 0 ≤ (c + f t) ^ 2 := fun _ _ => sq_nonneg _
    have hint_c : 0 ≤ ∫ t in (0 : ℝ)..s, (c + f t) ^ 2 :=
      intervalIntegral.integral_nonneg hs hnn
    have hexp : (fun t => (c + f t) ^ 2) = fun t => c ^ 2 + (2 * c) * f t + f t ^ 2 := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add
        ((intervalIntegrable_const (c := c ^ 2)).add (h1.const_mul (2 * c))) h2,
      intervalIntegral.integral_add (intervalIntegrable_const (c := c ^ 2)) (h1.const_mul (2 * c)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hint_c
    linarith
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hopt := hquad (-(∫ t in (0 : ℝ)..s, f t) / s)
  have hsimp : (-(∫ t in (0 : ℝ)..s, f t) / s) ^ 2 * s +
      2 * (-(∫ t in (0 : ℝ)..s, f t) / s) * (∫ t in (0 : ℝ)..s, f t) =
      -((∫ t in (0 : ℝ)..s, f t) ^ 2 / s) := by
    field_simp [hs_pos.ne']
    ring
  have hdiv : (∫ t in (0 : ℝ)..s, f t) ^ 2 / s ≤ ∫ t in (0 : ℝ)..s, f t ^ 2 := by linarith
  exact (div_le_iff₀ hs_pos).mp hdiv |> fun h => by linarith

/-- Energy identity of Lemma `fanprimitive`:
if `U 0 = 0`, `U' = f` everywhere, and `f` is continuous, then
`U r ^ 2 = 2 * ∫ t in (0:ℝ)..r, f t * U t`. -/
theorem fanprimitive_sq_identity {U f : ℝ → ℝ}
    (hU0 : U 0 = 0) (hderiv : ∀ t, HasDerivAt U (f t) t) (hf : Continuous f) (r : ℝ) :
    U r ^ 2 = 2 * ∫ t in (0 : ℝ)..r, f t * U t := by
  have hUcont : Continuous U := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hd : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt (fun x => U x ^ 2) (2 * (f t * U t)) t := by
    intro t _
    have h := (hderiv t).pow 2
    have hval : (2 : ℝ) * U t ^ (2 - 1) * f t = 2 * (f t * U t) := by ring
    exact hval ▸ h
  have hint : IntervalIntegrable (fun t => 2 * (f t * U t)) volume 0 r :=
    (continuous_const.mul (hf.mul hUcont)).intervalIntegrable 0 r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hU0, zero_pow (by norm_num), sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-- Block-matrix recovery inequalities of Lemma `ordinarymat` and Lemma `liftlocal`:
given submultiplicative matrix norm bounds on `B = T * C`, `D = C * Z`, and
`A = CinvT + B * Z`, the combined block-rotation error is controlled by `‖T‖, ‖Z‖, ‖C‖, ‖C⁻¹ᵀ - C‖`. -/
theorem block_recovery_bounds {nB nD nAC nT nZ nC nCdiff : ℝ}
    (_hnT : 0 ≤ nT) (hnZ : 0 ≤ nZ) (_hnC : 0 ≤ nC)
    (hB : nB ≤ nT * nC)
    (hD : nD ≤ nC * nZ)
    (hA : nAC ≤ nCdiff + nB * nZ) :
    nB + nD + nAC ≤ nCdiff + nC * (nT + nZ + nT * nZ) := by
  have hBZ : nB * nZ ≤ (nT * nC) * nZ := mul_le_mul_of_nonneg_right hB hnZ
  linarith

/-- Non-vacuous witness: `fanprimitive_sq_identity` on `U(t) = t`, `f(t) = 1` gives `r^2 = 2 ∫_0^r t dt`. -/
theorem witness_fanprimitive_linear (r : ℝ) :
    r ^ 2 = 2 * ∫ t in (0 : ℝ)..r, (1 : ℝ) * t :=
  fanprimitive_sq_identity (U := id) (f := fun _ => 1) rfl (fun t => hasDerivAt_id t) continuous_const r

end OrbitDynamics
end MarkedFibres
