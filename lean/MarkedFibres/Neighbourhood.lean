-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform neighbourhood for equivariant maps -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

open Quasi

/-- The radii and allowed errors are chosen before either cover. -/
theorem choose_quasi_scale {β : ℝ} (hb : 0 < β) :
    ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      6 * stepError n + 3 * (ε * (2*(n : ℝ)+1)) / 2 ≤ β := by
  have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 2))
  have ht : Tendsto (fun n => 6 * stepError n) atTop (𝓝 0) := by
    simpa only [stepError, sub_eq_add_neg, exp_add, Function.comp_def, mul_zero]
      using (hl.const_mul (exp (5/2))).const_mul 6
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (half_pos hb))).exists
  let ε := min 1 (β / (3 * (2*(n : ℝ)+1)))
  have he : 0 < ε := by unfold ε; positivity
  have hm := (le_div_iff₀ (by positivity : 0 < 3 * (2*(n : ℝ)+1))).mp
    (show ε ≤ β / (3 * (2*(n : ℝ)+1)) from min_le_right _ _)
  refine ⟨n, ε, he, min_le_left _ _, ?_⟩
  linarith

theorem bilip_quasi {ε : ℝ} (he : 0 ≤ ε) {f : P.X → Q.X} (hf : P.Bilip Q ε f) :
    P.Quasi Q ε f := by
  intro x y
  exact ⟨(sub_le_self _ he).trans (hf x y).1, (hf x y).2.trans (le_add_of_nonneg_right he)⟩

/-- A compact source quotient supplies a bounded fundamental set, of
unspecified radius. No bound on its size enters the choice of ε. -/
def BoundedQuotient : Prop := ∃ z : P.X, ∃ D : ℝ, P.Representatives z D

theorem quasi_fibres {H δ ε : ℝ} {n : ℕ} (hd : 0 < δ) (he : 0 < ε) (he1 : ε ≤ 1)
    (hs : 6 * stepError n + 3 * (ε * (2*(n : ℝ)+1)) / 2 ≤ tolerance δ)
    (hc : P.Comparison Q H) (hq : P.BoundedQuotient)
    {f : P.X → Q.X} (heq : P.Equivariant Q f) (hf : P.Quasi Q ε f) :
    P.Fibres Q δ := by
  obtain ⟨z, D, hD⟩ := hq
  obtain ⟨v₀, rfl⟩ := P.onto z
  obtain ⟨K, hk⟩ := hf.bounded he.le heq hc.diameter v₀ hD
  have ht (x : P.X) : P.ErrorAt Q x (f x) (tolerance δ) := by
    intro v w hv hw
    linarith only [hf.tripod he.le hv hw n, hf.boundary he1 he.le hc.strong hk hv hw n, hs]
  intro v w hvw
  exact (ht _).diameter hc hd le_rfl v w hvw rfl

/-- Metric implication of the neighbourhood theorem. The open uniform
small-fibre criterion is an explicit premise. The same ε works for all
parametrizations and deck actions. -/
theorem neighbourhood {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G U : Type} [TopologicalSpace U] {T : Motion G U}
      (X Y : Cover T) {H : ℝ}, X.Comparison Y H → X.BoundedQuotient → X.Criterion Y δ →
      ∀ f : X.X → Y.X, X.Equivariant Y f → (X.Quasi Y ε f ∨ X.Bilip Y ε f) →
        X.MarkedIsometric Y := by
  obtain ⟨n, ε, he, he1, hs⟩ := choose_quasi_scale (tolerance_pos hd)
  refine ⟨ε, he, ?_⟩
  intro G U _ T X Y H hc hq hi f heq hf
  apply X.marked_of_descends Y
  apply hi
  exact X.quasi_fibres Y hd he he1 hs hc hq heq (hf.elim id (X.bilip_quasi Y he.le))

end Cover
end MarkedFibres
