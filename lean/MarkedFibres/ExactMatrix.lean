-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Remainder
public import MarkedFibres.Moment
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Matrix form of `exactremainder` and coordinate line integrals of `mixed`

1. Proves the matrix-level identities of Theorem `exactremainder`:
   - `L = |det C| * √(det P)` and `Z = P^{-1/2} C^{-T} C^{-1} P^{-1/2}` satisfy
     `Z.IsHermitian`, `Z.PosDef`, `∀ i, 0 < Z.eigenvalues i`, and `L^2 * ∏ i, Z.eigenvalues i = 1`.
   - Nonnegativity of `tr(A * (Mᵀ * M))` for every positive semidefinite symmetric matrix `A`
     (giving `0 ≤ tr((K - a^2 I) T^2 P^{-1})`).
   - Trace power-series derivative `d/dt tr(T(t)^(k+1)) = (k + 1) tr(T(t)^k * T'(t))`,
     explaining the flow-invariant cancellation of `∫ tr(P^{-1} X T) = 0`.
2. Proves the full-line improper FTC identity `∫_{-∞}^∞ k(t) dt = g_+ - g_-` used for both
   coordinate line integrals in Theorem `mixed`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace ExactMatrix

open Filter Set Real MeasureTheory Matrix Finset
open scoped Topology

/-- Matrix determinant relation of Theorem `exactremainder`:
for invertible `C`, `P`, symmetric `Q` with `Q * Q = P⁻¹` and `0 < P.det`, setting
`Z = Q * C⁻¹ᵀ * C⁻¹ * Q` and `L = |C.det| * √(P.det)` gives `L^2 * Z.det = 1`. -/
theorem exactremainder_det_relation {d : ℕ}
    (C P Q : Matrix (Fin d) (Fin d) ℝ)
    (hC : IsUnit C.det) (hP : 0 < P.det) (hQ : Q * Q = P⁻¹) :
    (|C.det| * √P.det) ^ 2 * (Q * C⁻¹ᵀ * C⁻¹ * Q).det = 1 := by
  have hQdet2 : Q.det ^ 2 = (P.det)⁻¹ := by
    have h1 := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_nonsing_inv] at h1
    simpa [sq, Ring.inverse_eq_inv'] using h1
  have hCne : C.det ≠ 0 := isUnit_iff_ne_zero.mp hC
  have hCinv : C⁻¹.det = (C.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hZdet : (Q * C⁻¹ᵀ * C⁻¹ * Q).det = (P.det)⁻¹ * ((C.det) ^ 2)⁻¹ := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hCinv]
    calc Q.det * (C.det)⁻¹ * (C.det)⁻¹ * Q.det
        = Q.det ^ 2 * ((C.det) ^ 2)⁻¹ := by ring
      _ = (P.det)⁻¹ * ((C.det) ^ 2)⁻¹ := by rw [hQdet2]
  rw [hZdet, mul_pow, sq_abs, Real.sq_sqrt hP.le]
  field_simp [hP.ne', hCne]

/-- Symmetry and positive definiteness of `Z = Q * C⁻¹ᵀ * C⁻¹ * Q` for invertible `C, Q`
with `Qᵀ = Q`. -/
theorem Z_isHermitian_and_posDef {d : ℕ}
    (C Q : Matrix (Fin d) (Fin d) ℝ)
    (hC : IsUnit C.det) (hQ : IsUnit Q.det) (hQsym : Qᵀ = Q) :
    (Q * C⁻¹ᵀ * C⁻¹ * Q).PosDef := by
  have hsym : (Q * C⁻¹ᵀ * C⁻¹ * Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQsym, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx => ?_⟩
  set y : Fin d → ℝ := C⁻¹ *ᵥ (Q *ᵥ x)
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hQx : Q *ᵥ x = 0 := by
      calc Q *ᵥ x = (C * C⁻¹) *ᵥ (Q *ᵥ x) := by rw [Matrix.mul_nonsing_inv C hC, Matrix.one_mulVec]
        _ = C *ᵥ (C⁻¹ *ᵥ (Q *ᵥ x)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = C *ᵥ y := rfl
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hx0 : x = 0 := by
      calc x = (Q⁻¹ * Q) *ᵥ x := by rw [Matrix.nonsing_inv_mul Q hQ, Matrix.one_mulVec]
        _ = Q⁻¹ *ᵥ (Q *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hQx, Matrix.mulVec_zero]
    exact hx hx0
  have hquad : star x ⬝ᵥ ((Q * C⁻¹ᵀ * C⁻¹ * Q) *ᵥ x) = ∑ i : Fin d, (y i) ^ 2 := by
    have h1 : (Q * C⁻¹ᵀ * C⁻¹ * Q) *ᵥ x = (C⁻¹ * Q)ᵀ *ᵥ y := by
      simp only [y, Matrix.transpose_mul, hQsym, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
    change dotProduct ((C⁻¹ * Q) *ᵥ x) y = ∑ i : Fin d, (y i) ^ 2
    have h2 : (C⁻¹ * Q) *ᵥ x = y := by simp only [y, Matrix.mulVec_mulVec]
    rw [h2]
    simp only [dotProduct, sq]
  rw [hquad]
  have hex : ∃ i : Fin d, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy_ne (funext h)
  obtain ⟨i0, hi0⟩ := hex
  have hpos : 0 < (y i0) ^ 2 := sq_pos_of_ne_zero hi0
  have hle : (y i0) ^ 2 ≤ ∑ i : Fin d, (y i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (y i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
  linarith

/-- Spectral bridge for Theorem `exactremainder`:
for `Z = Q * C⁻¹ᵀ * C⁻¹ * Q` (`C, Q` invertible, `Qᵀ = Q`, `Q * Q = P⁻¹`, `0 < P.det`),
the eigenvalues `hZ.eigenvalues` are strictly positive and satisfy
`(|C.det| * √P.det)^2 * ∏ i, hZ.eigenvalues i = 1` — matching `Spectral.Data.det` exactly! -/
theorem exactremainder_eigenvalues_bridge {d : ℕ}
    (C P Q : Matrix (Fin d) (Fin d) ℝ)
    (hC : IsUnit C.det) (hQ : IsUnit Q.det) (hQsym : Qᵀ = Q)
    (hP : 0 < P.det) (hQsq : Q * Q = P⁻¹) :
    let Z := Q * C⁻¹ᵀ * C⁻¹ * Q
    have hpd : Z.PosDef := Z_isHermitian_and_posDef C Q hC hQ hQsym
    (∀ i, 0 < hpd.isHermitian.eigenvalues i) ∧
    (|C.det| * √P.det) ^ 2 * (∏ i : Fin d, hpd.isHermitian.eigenvalues i) = 1 := by
  intro Z hpd
  refine ⟨fun i => hpd.eigenvalues_pos i, ?_⟩
  have hdet : (∏ i : Fin d, hpd.isHermitian.eigenvalues i) = Z.det := by
    simpa using hpd.isHermitian.det_eq_prod_eigenvalues.symm
  rw [hdet]
  exact exactremainder_det_relation C P Q hC hP hQsq

/-- Nonnegativity of `tr(A * (Mᵀ * M))` for any quadratic-nonnegative matrix `A`
(gives `0 ≤ tr((K - a^2 I) * T^2 * P^{-1})` in Theorem `exactremainder` since
`T^2 P^{-1} = (P^{-1/2} T)ᵀ (P^{-1/2} T)` when `T` and `P^{-1/2}` commute). -/
theorem trace_psd_mul_gram_nonneg {d : ℕ}
    (A M : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x (A *ᵥ x)) :
    0 ≤ Matrix.trace (A * (Mᵀ * M)) := by
  have htr : Matrix.trace (A * (Mᵀ * M)) =
      ∑ i : Fin d, dotProduct (M.row i) (A *ᵥ M.row i) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Mᵀ) M]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, Matrix.row_apply]
  rw [htr]
  exact Finset.sum_nonneg fun i _ => hA (M.row i)

/-- Trace of the derivative of `T(t)^(k+1)` along a differentiable matrix curve:
`HasDerivAt (fun s => Matrix.trace (T s ^ (k + 1))) ((k + 1) * Matrix.trace (T t ^ k * T' t)) t`. -/
theorem hasDerivAt_trace_pow {d : ℕ} {T T' : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hT : ∀ i j, HasDerivAt (fun s => T s i j) (T' t i j) t) (k : ℕ) :
    HasDerivAt (fun s => Matrix.trace (T s ^ (k + 1)))
      (((k + 1 : ℕ) : ℝ) * Matrix.trace (T t ^ k * T' t)) t := by
  have hmat_mul : ∀ {U V : ℝ → Matrix (Fin d) (Fin d) ℝ} {U' V' : Matrix (Fin d) (Fin d) ℝ},
      (∀ i j, HasDerivAt (fun s => U s i j) (U' i j) t) →
      (∀ i j, HasDerivAt (fun s => V s i j) (V' i j) t) →
      ∀ i j, HasDerivAt (fun s => (U s * V s) i j) ((U' * V t + U t * V') i j) t := by
    intro U V U' V' hU hV i j
    simp only [Matrix.mul_apply, Matrix.add_apply]
    have hsum : HasDerivAt (fun s => ∑ l : Fin d, U s i l * V s l j)
        (∑ l : Fin d, (U' i l * V t l j + U t i l * V' l j)) t :=
      HasDerivAt.fun_sum fun l _ => (hU i l).mul (hV l j)
    rwa [Finset.sum_add_distrib] at hsum
  have hpow_entry : ∀ n : ℕ, ∀ i j,
      HasDerivAt (fun s => (T s ^ n) i j)
        ((∑ r ∈ Finset.range n, T t ^ r * T' t * T t ^ (n - 1 - r)) i j) t := by
    intro n
    induction n with
    | zero =>
      intro i j
      simpa using hasDerivAt_const t ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
    | succ n ih =>
      intro i j
      have hm := hmat_mul ih hT i j
      have hsum_eq : (∑ r ∈ Finset.range n, T t ^ r * T' t * T t ^ (n - 1 - r)) * T t +
          T t ^ n * T' t = ∑ r ∈ Finset.range (n + 1), T t ^ r * T' t * T t ^ (n - r) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        rw [Matrix.mul_assoc, ← pow_succ, show n - 1 - r + 1 = n - r by omega]
      rw [hsum_eq] at hm
      simpa [pow_succ] using hm
  have htr_sum : Matrix.trace (∑ r ∈ Finset.range (k + 1), T t ^ r * T' t * T t ^ (k - r)) =
      ((k + 1 : ℕ) : ℝ) * Matrix.trace (T t ^ k * T' t) := by
    rw [Matrix.trace_sum]
    have hterm : ∀ r ∈ Finset.range (k + 1),
        Matrix.trace (T t ^ r * T' t * T t ^ (k - r)) = Matrix.trace (T t ^ k * T' t) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Matrix.trace_mul_comm (T t ^ r * T' t) (T t ^ (k - r)), ← Matrix.mul_assoc,
        ← pow_add, show k - r + r = k by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum : HasDerivAt (fun s => ∑ i : Fin d, (T s ^ (k + 1)) i i)
      (∑ i : Fin d, (∑ r ∈ Finset.range (k + 1), T t ^ r * T' t * T t ^ (k - r)) i i) t :=
    HasDerivAt.fun_sum fun i _ => hpow_entry (k + 1) i i
  change HasDerivAt (fun s => ∑ i : Fin d, (T s ^ (k + 1)) i i) _ t
  rwa [show (∑ i : Fin d, (∑ r ∈ Finset.range (k + 1), T t ^ r * T' t * T t ^ (k - r)) i i) =
      ((k + 1 : ℕ) : ℝ) * Matrix.trace (T t ^ k * T' t) from htr_sum] at hsum

/-- Full-line improper integral from antiderivative limits (`Theorem mixed` coordinate marginals):
if `g' = k` everywhere, `k` is integrable on `ℝ`, `g(t) → g_+` as `t → +∞`, and `g(t) → g_-`
as `t → -∞`, then `∫ t : ℝ, k t = g_+ - g_-`. -/
theorem integral_univ_eq_sub_limits {g k : ℝ → ℝ} {gplus gminus : ℝ}
    (hderiv : ∀ t, HasDerivAt g (k t) t)
    (hint : Integrable k volume)
    (hplus : Tendsto g atTop (𝓝 gplus))
    (hminus : Tendsto g atBot (𝓝 gminus)) :
    (∫ t : ℝ, k t) = gplus - gminus := by
  have h1 : (∫ t in Ioi (0 : ℝ), k t) = gplus - g 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint.integrableOn hplus
  have h2 : (∫ t in Iic (0 : ℝ), k t) = g 0 - gminus :=
    MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint.integrableOn hminus
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1 hx2
  have hsplit : (∫ t : ℝ, k t) = (∫ t in Iic (0 : ℝ), k t) + ∫ t in Ioi (0 : ℝ), k t := by
    rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
  linarith

/-- Non-vacuous witness: `exactremainder_det_relation` at `C = P = Q = 1` in dimension `d = 3`. -/
theorem witness_det_identity_d3 :
    (|(1 : Matrix (Fin 3) (Fin 3) ℝ).det| * √(1 : Matrix (Fin 3) (Fin 3) ℝ).det) ^ 2 *
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ᵀ *
        (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * 1).det = 1 :=
  exactremainder_det_relation 1 1 1 (by simp) (by simp) (by
    rw [Matrix.mul_one]
    exact (Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 3) (Fin 3) ℝ))).symm)

end ExactMatrix
end MarkedFibres
