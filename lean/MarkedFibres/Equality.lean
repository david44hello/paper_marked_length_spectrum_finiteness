-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Crossing
public import MarkedFibres.Orbit
import Mathlib.Tactic.Linarith

/-! # From the integral equality to vanishing of every focal time -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open MeasureTheory
namespace Focal
namespace CrossingData

variable {d : ℕ} {V : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [CompactSpace V] {μ : Measure V} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {α : ℝ} (A : CrossingData μ d α)

theorem constant_times
    (flows : ∀ i, Orbit μ (fun v => A.τ v i) (fun v => A.D v i))
    (dense : ∀ i, ∃ v, DenseRange fun t => (flows i).move t v)
    (he : (∫ v, coeff (A.D v) ∂μ) = 1) (v w : V) (i : Fin d) :
    A.τ v i = A.τ w i := by
  obtain ⟨x, hx⟩ := dense i
  have hd : ∀ᵐ u ∂μ, A.D u i = 1 := (A.coefficient_equality.mp he).mono (fun _ h => h i)
  exact ((flows i).constant hd x hx v).trans ((flows i).constant hd x hx w).symm

/-- One sphere suffices once every ordered time is constant on the
bundle. Adjacent meetings make the list constant in the index, and
reversal then makes this common constant zero. -/
theorem zero_times [NeZero d]
    (flows : ∀ i, Orbit μ (fun v => A.τ v i) (fun v => A.D v i))
    (dense : ∀ i, ∃ v, DenseRange fun t => (flows i).move t v)
    {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Crossing.Directions S E} (ho : Crossing.EvenObstruction B)
    (P : Crossing.Pencil B d) (sel : P.Selection)
    (lift : S → V) (respect : ∀ v, A.τ (lift v) = P.τ v) (u : S)
    (he : (∫ v, coeff (A.D v) ∂μ) = 1) (v : V) (i : Fin d) : A.τ v i = 0 := by
  have same (j k : Fin d) (h : j.val + 1 = k.val) : A.τ v j = A.τ v k := by
    obtain ⟨s, hs⟩ := P.crossing ho sel j k h
    rw [A.constant_times flows dense he v (lift s) j, A.constant_times flows dense he v (lift s) k,
      respect, hs]
  have eq (j k : Fin d) (h : j ≤ k) : A.τ v j = A.τ v k := by
    obtain ⟨j, hj⟩ := j
    obtain ⟨k, hk⟩ := k
    simp only [Fin.mk_le_mk] at h
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      exact (ih (by omega)).trans (same ⟨k, by omega⟩ ⟨k+1, hk⟩ rfl)
  have hi : A.τ v i = A.τ v i.rev := (eq 0 i (Fin.zero_le _)).symm.trans
    (eq 0 i.rev (Fin.zero_le _))
  have hr : A.τ v i = -A.τ v i.rev := by
    rw [A.constant_times flows dense he v (lift (B.rev u)) i,
      A.constant_times flows dense he v (lift u) i.rev, respect, respect, P.flip_times]
  linarith

end CrossingData
end Focal

end MarkedFibres
