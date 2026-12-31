-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.ChainAngular
public import MarkedFibres.StretchGap
public import MarkedFibres.Stretch
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # End-to-end angular chain, singular linear map obstruction, and wiring to `Stretch.Tests`

1. Wires `ChainAngular.dyadic_partition_bound`, `exists_le_of_integral_le`, `two_arc_bound`,
   and `chainangular_scaling` into the complete end-to-end proof of Lemma `chainangular`:
   `m ^ ((d + 2) / 2) ≤ C_d * ∫ ‖u v - R v‖^2 dμ(v)`.
2. Proves the two linear-algebra obstructions in the proof of Lemma `stretchgap`:
   - Any nonzero singular linear map `L : E →L[ℝ] F` maps two distinct unit vectors
     `v₁ ≠ v₂` off `ker L` to the exact same normalized direction.
   - An odd unit-valued map `A(-v) = -A(v)` cannot be constant.
3. Connects Lemma `stretchgap` directly to the `angular` field of `Stretch.Tests`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace AngularEndToEnd

open Filter Set Real MeasureTheory Finset
open scoped Topology RealInnerProductSpace

/-- Packaged spherical shortest-arc expectation bound for Lemma `chainangular`:
at every `v : S` and dyadic scale `J` (`r = 2^{-J}`), there is a finite chain length `L`
and measurable two-arc family `(c₁ q, c₂ q)` ending at `q` and `rev q` whose expected
combined chain cost obeys the polar-coordinate estimate with density bound `t^{-d}` and
speed bound `π`. -/
structure ArcExpectation {S E : Type} [MeasurableSpace S] [NormedAddCommGroup E]
    (μ : Measure S) (rev : S → S) (u R : S → E) (d : ℕ) (Carc : ℝ) where
  len : S → ℕ → ℕ
  c1 : ∀ v J, S → Fin (len v J + 1) → S
  c2 : ∀ v J, S → Fin (len v J + 1) → S
  end1 : ∀ v J q, c1 v J q (Fin.last (len v J)) = q
  end2 : ∀ v J q, c2 v J q (Fin.last (len v J)) = rev q
  int_cost : ∀ v J, Integrable (fun q =>
    ChainAngular.chainCost rev u R v (c1 v J q) +
    ChainAngular.chainCost rev u R v (c2 v J q)) μ
  exp_bound : ∀ (v : S) (J : ℕ),
    let r : ℝ := (2 : ℝ) ^ (-(J : ℤ))
    let η : ℝ := ∫ x, ChainAngular.pairErr rev u R x ∂μ
    (∫ q, (ChainAngular.chainCost rev u R v (c1 v J q) +
           ChainAngular.chainCost rev u R v (c2 v J q)) ∂μ) ≤
      Carc * (r ^ 2 + ∑ j ∈ Finset.range J,
        let s : ℝ := (2 : ℝ) ^ j * r
        let N : ℝ := (Nat.ceil (((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2)) : ℝ)
        s ^ 2 / N + N * s ^ (-(d : ℤ)) * η)

/-- End-to-end Lemma `chainangular` (Section 16):
wires `ArcExpectation`, `dyadic_partition_bound`, `exists_le_of_integral_le`,
`two_arc_bound`, and `chainangular_scaling` to deduce
`m ^ ((d + 2) / 2) ≤ C_d * ∫ pairErr rev u R dμ`. -/
theorem chainangular_end_to_end {S E : Type} [MeasurableSpace S] [NormedAddCommGroup E]
    {μ : Measure S} [IsProbabilityMeasure μ]
    {rev : S → S} {u R : S → E} {b : S → ℝ} {d : ℕ} (hd : 3 ≤ d)
    {C_pair Carc m : ℝ} (hCp : 0 < C_pair) (hCa : 0 < Carc)
    (hanti : ∀ x, 0 ≤ b x + b (rev x))
    (hpair : ∀ x y, ‖u x + u y‖ ≤ 1 → b x + b y ≤ C_pair * ‖u x + u y‖ ^ 2)
    (A : ArcExpectation μ rev u R d Carc)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hm_le : ∀ B : ℝ, (∀ v, b v ≤ B) → m ≤ B) :
    ∃ C_d : ℝ, 0 < C_d ∧
      m ^ (((d : ℝ) + 2) / 2) ≤ C_d * ∫ x, ChainAngular.pairErr rev u R x ∂μ := by
  set η := ∫ x, ChainAngular.pairErr rev u R x ∂μ
  have hη0 : 0 ≤ η := integral_nonneg fun x => ChainAngular.pairErr_nonneg rev u R x
  -- Choose J0 large enough that 13 * Carc * (2^{-J0})^2 ≤ 1/6
  obtain ⟨J0, hJ0_gt⟩ := exists_nat_gt (Real.sqrt (78 * Carc) + 1)
  have hJ0_small : ∀ J : ℕ, J0 ≤ J → 13 * Carc * ((2 : ℝ) ^ (-(J : ℤ))) ^ 2 ≤ 1 / 6 := by
    intro J hJ
    have h2pow : (J0 : ℝ) ≤ (2 : ℝ) ^ J := by
      have h1 : J0 ≤ 2 ^ J0 := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ J0 ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ
      exact_mod_cast h1.trans h2
    have hsq_pos : Real.sqrt (78 * Carc) < (2 : ℝ) ^ J := by linarith
    have hsq : 78 * Carc ≤ ((2 : ℝ) ^ J) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_pos.le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have h2pos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ 2 := by positivity
    rw [zpow_neg, zpow_natCast, inv_pow]
    have h1 : 13 * Carc * (((2 : ℝ) ^ J) ^ 2)⁻¹ = (13 * Carc) / ((2 : ℝ) ^ J) ^ 2 := by ring
    rw [h1, div_le_iff₀ h2pos]
    linarith
  set K := 52 * C_pair * Carc
  have hK : 0 < K := by positivity
  have hdyadic : ∀ J : ℕ, J0 ≤ J → η ≤ ((2 : ℝ) ^ (-(J : ℤ))) ^ (d + 2) →
      m ≤ K * ((2 : ℝ) ^ (-(J : ℤ))) ^ 2 := by
    intro J hJ hη
    apply hm_le
    intro v
    set r : ℝ := (2 : ℝ) ^ (-(J : ℤ))
    have hpart := ChainAngular.dyadic_partition_bound hd hη0 hη
    have hexp := A.exp_bound v J
    have htot : (∫ q, (ChainAngular.chainCost rev u R v (A.c1 v J q) +
        ChainAngular.chainCost rev u R v (A.c2 v J q)) ∂μ) ≤ 13 * Carc * r ^ 2 := by
      have h1 : r ^ 2 + (∑ j ∈ Finset.range J,
          let s : ℝ := (2 : ℝ) ^ j * r
          let N : ℝ := (Nat.ceil (((2 : ℝ) ^ j) ^ ((1 : ℝ) + (d : ℝ) / 2)) : ℝ)
          s ^ 2 / N + N * s ^ (-(d : ℤ)) * η) ≤ 13 * r ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hCa.le
      linarith
    obtain ⟨q, hq⟩ := ChainAngular.exists_le_of_integral_le (A.int_cost v J) htot
    have hsmall : ChainAngular.chainCost rev u R v (A.c1 v J q) +
        ChainAngular.chainCost rev u R v (A.c2 v J q) ≤ 1 / 6 :=
      hq.trans (hJ0_small J hJ)
    have hbv := ChainAngular.two_arc_bound rev u R b hCp.le hanti hpair v q
      (A.c1 v J q) (A.c2 v J q) (A.end1 v J q) (A.end2 v J q) hsmall
    have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4 * C_pair by positivity)
    unfold K
    linarith
  have hscal := ChainAngular.chainangular_scaling hd hK hm0 hm1 hη0 hdyadic
  refine ⟨max ((2 : ℝ) ^ ((J0 : ℤ) * (d + 2))) ((4 * K) ^ (((d : ℝ) + 2) / 2)), ?_, hscal⟩
  exact lt_max_of_lt_left (by positivity)

/-- Reversal symmetry halves `∫ pairErr`: if `rev` preserves `μ` and `R (rev v) = -R v`,
then `∫ pairErr rev u R dμ = 2 * ∫ ‖u v - R v‖^2 dμ`. -/
theorem integral_pairErr_eq_two_mul {S E : Type} [MeasurableSpace S] [NormedAddCommGroup E]
    {μ : Measure S} {e : S ≃ᵐ S} {u R : S → E}
    (hmp : MeasurePreserving e μ μ)
    (hRodd : ∀ v, R (e v) = -R v)
    (hint : Integrable (fun v => ‖u v - R v‖ ^ 2) μ)
    (hint_rev : Integrable (fun v => ‖u (e v) - R (e v)‖ ^ 2) μ) :
    (∫ v, ChainAngular.pairErr e u R v ∂μ) = 2 * ∫ v, ‖u v - R v‖ ^ 2 ∂μ := by
  have hterm2 : (fun v => ‖u (e v) + R v‖ ^ 2) = fun v => ‖u (e v) - R (e v)‖ ^ 2 := by
    ext v; rw [hRodd v, sub_neg_eq_add]
  have hint2 : Integrable (fun v => ‖u (e v) + R v‖ ^ 2) μ := by rwa [hterm2]
  unfold ChainAngular.pairErr
  rw [integral_add hint hint2, hterm2]
  have hcomp : (∫ v, ‖u (e v) - R (e v)‖ ^ 2 ∂μ) = ∫ v, ‖u v - R v‖ ^ 2 ∂μ :=
    hmp.integral_comp' (f := e) (g := fun v => ‖u v - R v‖ ^ 2)
  linarith

/-- Singular linear map obstruction from Lemma `stretchgap`:
if `L : E →L[ℝ] F` is nonzero (`L w ≠ 0`) and has a nontrivial kernel (`k ≠ 0`, `L k = 0`),
then there exist two distinct unit vectors `v₁ ≠ v₂` with `L v₁ ≠ 0`, `L v₂ ≠ 0`, and
identical normalized images `‖L v₁‖⁻¹ • L v₁ = ‖L v₂‖⁻¹ • L v₂`. -/
theorem singular_map_collides_unit_vectors {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {k w : E} (hk0 : k ≠ 0) (hk : L k = 0) (hw : L w ≠ 0) :
    ∃ v1 v2 : E, ‖v1‖ = 1 ∧ ‖v2‖ = 1 ∧ v1 ≠ v2 ∧ L v1 ≠ 0 ∧ L v2 ≠ 0 ∧
      ‖L v1‖⁻¹ • L v1 = ‖L v2‖⁻¹ • L v2 := by
  -- Project w orthogonally to k: wp = w - (⟪w, k⟫ / ‖k‖^2) • k
  set wp : E := w - (⟪w, k⟫ / ‖k‖ ^ 2) • k
  have hk_norm_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hLwp : L wp = L w := by
    unfold wp; rw [map_sub, map_smul, hk, smul_zero, sub_zero]
  have horth : ⟪wp, k⟫ = 0 := by
    unfold wp
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    have hne : ‖k‖ ^ 2 ≠ 0 := (sq_pos_of_pos hk_norm_pos).ne'
    simp [div_mul_cancel₀ _ hne]
  have hnorm_eq : ‖wp + k‖ = ‖wp - k‖ := by
    have h1 : ‖wp + k‖ ^ 2 = ‖wp‖ ^ 2 + ‖k‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; ring
    have h2 : ‖wp - k‖ ^ 2 = ‖wp‖ ^ 2 + ‖k‖ ^ 2 := by
      rw [norm_sub_sq_real, horth]; ring
    nlinarith [norm_nonneg (wp + k), norm_nonneg (wp - k)]
  have hu_pos : 0 < ‖wp + k‖ := by
    have hsq : 0 < ‖wp + k‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; positivity
    exact sq_pos_iff.mp hsq |> fun hne => lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  set c := ‖wp + k‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hu_pos
  set v1 := c • (wp + k)
  set v2 := c • (wp - k)
  have hv1_norm : ‖v1‖ = 1 := by
    unfold v1 c
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hv2_norm : ‖v2‖ = 1 := by
    unfold v2 c
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), ← hnorm_eq, inv_mul_cancel₀ hu_pos.ne']
  have hne : v1 ≠ v2 := by
    intro heq
    have hdiff : v1 - v2 = (2 * c) • k := by
      unfold v1 v2
      rw [← smul_sub, show (wp + k) - (wp - k) = (2 : ℝ) • k by module, smul_smul, mul_comm]
    rw [heq, sub_self] at hdiff
    rcases smul_eq_zero.mp hdiff.symm with hc0 | hk'
    · linarith
    · exact hk0 hk'
  have hLv1 : L v1 = c • L w := by
    unfold v1; rw [map_smul, map_add, hLwp, hk, add_zero]
  have hLv2 : L v2 = c • L w := by
    unfold v2; rw [map_smul, map_sub, hLwp, hk, sub_zero]
  have hLv1_ne : L v1 ≠ 0 := by
    rw [hLv1]
    exact smul_ne_zero hc_pos.ne' hw
  refine ⟨v1, v2, hv1_norm, hv2_norm, hne, hLv1_ne, by rwa [hLv2, ← hLv1], ?_⟩
  rw [hLv1, hLv2]

/-- Remote-pole oddness obstruction from Lemma `stretchgap`:
an odd unit-valued map cannot be constant. -/
theorem odd_unit_not_const {E F : Type} [AddGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → F} {v : E} {c : F}
    (hodd : A (-v) = -A v) (hunit : ‖A v‖ = 1) (h1 : A v = c) (h2 : A (-v) = c) : False := by
  have hc0 : c = 0 := by
    have hneg : c = -c := h2.symm.trans (hodd.trans (congrArg Neg.neg h1))
    have h2c : (2 : ℝ) • c = 0 := by
      rw [two_smul]
      calc c + c = c + (-c) := congrArg (c + ·) hneg
        _ = 0 := add_neg_cancel c
    exact (smul_eq_zero.mp h2c).resolve_left (by norm_num)
  rw [h1, hc0, norm_zero] at hunit
  norm_num at hunit

/-- Connecting Lemma `stretchgap` directly to the `angular` hypothesis of `Stretch.Tests`:
if `E(x) = ∫ ‖L_x v‖ dv`, `e(x) = E(x) - ∫ ⟨L_x v, u_x(v)⟩ dv`, and `StretchGap` holds at `x`,
then `c * a(x)^p * E(x) ≤ e(x)` (including when `E(x) = 0`). -/
theorem angular_test_of_stretchgap {Eval Ival a c p : ℝ}
    (hsg : Ival ≤ (1 - c * a ^ p) * Eval) :
    c * a ^ p * Eval ≤ Eval - Ival := by
  linarith

/-- Concrete non-vacuous witness for `ArcExpectation` on `Unit` with `Measure.dirac ()`,
`d = 3`, and `Carc = 1`. -/
def witnessArcExpectation :
    ArcExpectation (Measure.dirac ()) id (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => (0 : ℝ)) 3 1 where
  len := fun _ _ => 0
  c1 := fun _ _ q _ => q
  c2 := fun _ _ q _ => q
  end1 := fun _ _ _ => rfl
  end2 := fun _ _ _ => rfl
  int_cost := fun _ _ => by
    simp [ChainAngular.chainCost, ChainAngular.pairErr]
  exp_bound := fun v J => by
    have hzero : ∀ q, ChainAngular.chainCost id
        (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => (0 : ℝ)) v (fun _ : Fin 1 => q) = 0 := by
      intro q
      simp [ChainAngular.chainCost, ChainAngular.pairErr]
    simp only [hzero, add_zero, integral_zero, one_mul]
    have hsum : 0 ≤ ∑ j ∈ Finset.range J,
        let s : ℝ := (2 : ℝ) ^ j * (2 : ℝ) ^ (-(J : ℤ))
        let N : ℝ := (Nat.ceil (((2 : ℝ) ^ j) ^ ((1 : ℝ) + (3 : ℝ) / 2)) : ℝ)
        s ^ 2 / N + N * s ^ (-(3 : ℤ)) *
          ∫ x, ChainAngular.pairErr id (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => (0 : ℝ)) x
            ∂Measure.dirac () := by
      apply Finset.sum_nonneg
      intro j _
      have hη : 0 ≤ ∫ x, ChainAngular.pairErr id (fun _ : Unit => (0 : ℝ))
          (fun _ : Unit => (0 : ℝ)) x ∂Measure.dirac () :=
        integral_nonneg fun x => ChainAngular.pairErr_nonneg _ _ _ x
      positivity
    exact add_nonneg (sq_nonneg _) hsum

/-- Non-vacuous witness: `singular_map_collides_unit_vectors` on `ℝ² → ℝ` given by `(x, y) ↦ x`. -/
theorem witness_singular_collision :
    ∃ v1 v2 : EuclideanSpace ℝ (Fin 2), ‖v1‖ = 1 ∧ ‖v2‖ = 1 ∧ v1 ≠ v2 ∧
      v1 0 ≠ 0 ∧ v2 0 ≠ 0 ∧ ‖v1 0‖⁻¹ • v1 0 = ‖v2 0‖⁻¹ • v2 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hk0 : k ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simp [k] at this
  have hk : L k = 0 := by simp [L, k]
  have hw : L w ≠ 0 := by simp [L, w]
  exact singular_map_collides_unit_vectors L hk0 hk hw

end AngularEndToEnd
end MarkedFibres
