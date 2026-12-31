-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Uniform
public import MarkedFibres.LargeC
public import MarkedFibres.LocalSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Radial curvature transfer assembly (Sections 12, 14, 15 of Theorem `unif`)

Connects our proved lemmas (`LargeC`, `Remainder`, `LocalSpread`, `PatchAnalysis`)
directly into `Round.Transfer` and `Round.Averages` of `MarkedFibres/Uniform.lean`:
1. Constructs `Round.Transfer C ε D mixed` from the radial-curvature error, Bianchi
   replacement (`eq:bianchi-replacement`), and symmetric bilinear replacement
   (`LocalSpread.symmetric_bilinear_replacement`).
2. Proves the exceptional-fibre Markov + Cauchy–Schwarz contribution `O(√ε D)`
   for `{y | b y > ε}` (Section 15, "Exceptional base points").
3. Proves the Hilbert–Schmidt exact remainder corollary from `Remainder.lean`:
   `∫ ∑ (√(z i) - 1)^2 + ∫ q ≤ 2 * A.deficit`.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
namespace RadialTransfer

open Filter Set Real MeasureTheory
open scoped Topology

/-- Assembling `Round.Transfer` from the three Section 14 estimates:
radial error `|D - raw| ≤ C1 ε D`, Bianchi replacement `|raw - reg| ≤ C2 ε D`,
and signed-degree bilinear replacement `|2 reg - mixed| ≤ C3 ε D`, with `C = max C1 (max C2 C3)`. -/
def buildTransfer {C1 C2 C3 ε D raw reg mixed : ℝ}
    (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (h1 : |D - raw| ≤ C1 * ε * D)
    (h2 : |raw - reg| ≤ C2 * ε * D)
    (h3 : |2 * reg - mixed| ≤ C3 * ε * D) :
    Round.Transfer (max C1 (max C2 C3)) ε D mixed where
  raw := raw
  regular := reg
  radial := h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hε) hD)
  replacement := h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε) hD)
  signed_degree := h3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε) hD)

/-- Exceptional-fibre contribution bound (Section 15, "Exceptional base points"):
if the bad set `B = {y | b y > ε}` has measure `μ(B) ≤ C_b D / ε`, `‖V‖_∞ ≤ M ε`,
and `‖d_w V‖_2 ≤ C_v √D`, then by Cauchy–Schwarz the integral of `|V| |d_w V|` over `B`
is at most `(M C_v √C_b) √ε D`. -/
theorem exceptional_set_cauchy_schwarz {I_bad μB Vinf gradL2 Cb M Cv ε D : ℝ}
    (hε : 0 < ε) (hD : 0 ≤ D) (hCb : 0 ≤ Cb) (hM : 0 ≤ M) (_hCv : 0 ≤ Cv)
    (_hμB_nn : 0 ≤ μB) (_hVinf_nn : 0 ≤ Vinf) (hgrad_nn : 0 ≤ gradL2)
    (hCS : I_bad ≤ Vinf * √μB * gradL2)
    (hmeas : μB ≤ Cb * D / ε)
    (hV : Vinf ≤ M * ε)
    (hG : gradL2 ≤ Cv * √D) :
    I_bad ≤ (M * Cv * √Cb) * √ε * D := by
  have hsqrtB : √μB ≤ √Cb * √D / √ε := by
    have h1 := Real.sqrt_le_sqrt hmeas
    rw [Real.sqrt_div (mul_nonneg hCb hD), Real.sqrt_mul hCb] at h1
    exact h1
  have hstep : I_bad ≤ (M * ε) * (√Cb * √D / √ε) * (Cv * √D) := by
    have h1 : Vinf * √μB ≤ (M * ε) * (√Cb * √D / √ε) :=
      mul_le_mul hV hsqrtB (Real.sqrt_nonneg _) (by positivity)
    exact hCS.trans (mul_le_mul h1 hG hgrad_nn (by positivity))
  refine hstep.trans_eq ?_
  have hsqD : √D * √D = D := Real.mul_self_sqrt hD
  have hsqE : ε / √ε = √ε := by
    have hne : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    rw [div_eq_iff hne, Real.mul_self_sqrt hε.le]
  calc (M * ε) * (√Cb * √D / √ε) * (Cv * √D)
      = (M * Cv * √Cb) * (ε / √ε) * (√D * √D) := by ring
    _ = (M * Cv * √Cb) * √ε * D := by rw [hsqE, hsqD]

/-- Hilbert–Schmidt remainder corollary of Theorem `exactremainder` (Section 8.1):
`∫ (∑_i (√(z v i) - 1)^2) + ∫ q ≤ 2 * A.deficit` for ANY flow-invariant measure
satisfying `A.TraceIdentity`. -/
theorem exact_remainder_hs {V : Type} [MeasurableSpace V] {μ : Measure V} {d : ℕ}
    (A : Spectral.Data μ d) (ht : A.TraceIdentity)
    (hhs_int : Integrable (fun v => ∑ i : Fin d, (√(A.z v i) - 1) ^ 2) μ) :
    (∫ v, (∑ i : Fin d, (√(A.z v i) - 1) ^ 2) ∂μ) + (∫ v, A.q v ∂μ) ≤ 2 * A.deficit := by
  have hle : (∫ v, (∑ i : Fin d, (√(A.z v i) - 1) ^ 2) ∂μ) ≤ ∫ v, Spectral.loss (A.z v) ∂μ :=
    integral_mono hhs_int A.integrable_z (fun v => Spectral.hs_bound (A.eigen_pos v))
  have hl_nn : 0 ≤ ∫ v, entropy (A.L v) ∂μ :=
    integral_nonneg fun v => entropy_nonneg (A.pos v)
  have hex := A.exact_remainder ht
  linarith

/-- Non-vacuous witness at positive deficit `D = 1, ε = 1/10`:
`buildTransfer` produces a valid `Round.Transfer 1 (1/10) 1 (21/10)` satisfying
`|2 * 1 - 21/10| ≤ 5 * 1 * (1/10) * 1`. -/
def witnessTransferPos : Round.Transfer (max 1 (max 1 1)) (1 / 10) 1 (21 / 10) :=
  buildTransfer (C1 := 1) (C2 := 1) (C3 := 1) (raw := 1) (reg := 1) (mixed := 21 / 10)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num)

theorem witness_transfer_target : |2 * (1 : ℝ) - 21 / 10| ≤ 5 * max 1 (max 1 1) * (1 / 10) * 1 :=
  witnessTransferPos.target

end RadialTransfer
end MarkedFibres
