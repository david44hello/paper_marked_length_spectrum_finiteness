-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith

/-! # Antipodal obstruction for ordered crossings -/
@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace
namespace Crossing

variable {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinates on a direction sphere. -/
structure Directions (S E : Type) [TopologicalSpace S] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  normal : S → E
  rev : S → S
  invol : Function.Involutive rev
  cont : Continuous rev
  antipode : ∀ v, normal (rev v) = -normal v
  free : ∀ v, rev v ≠ v

/-- The even-field obstruction of Szabó, used in the argument of
Gilkey, Ivanova and Zhang. -/
def EvenObstruction (B : Directions S E) : Prop :=
  ∀ s : S → E, Continuous s → (∀ v, ⟪B.normal v, s v⟫ = 0) →
    (∀ v, s (B.rev v) = s v) → ∃ v, s v = 0

/-- Data supplied by a continuous subbundle of positive rank, using
a section over the punctured sphere tapered to zero at the puncture. -/
structure Section (B : Directions S E) (F : S → Submodule ℝ E) where
  hole : S
  field : S → E
  cont : Continuous field
  tangent : ∀ v, ⟪B.normal v, field v⟫ = 0
  member : ∀ v, field v ∈ F v
  nonzero : ∀ v, v ≠ hole → field v ≠ 0

variable {B : Directions S E}

theorem antipodal_intersection (ho : EvenObstruction B) (F : S → Submodule ℝ E)
    (s : Section B F) : ∃ v a, a ≠ (0 : E) ∧ a ∈ F v ∧ a ∈ F (B.rev v) := by
  let u (v) := s.field v + s.field (B.rev v)
  have hc : Continuous u := s.cont.add (s.cont.comp B.cont)
  have ht (v : S) : ⟪B.normal v, u v⟫ = 0 := by
    have h := s.tangent (B.rev v)
    rw [B.antipode, inner_neg_left, neg_eq_zero] at h
    unfold u
    rw [inner_add_right, s.tangent, h, add_zero]
  have he (v : S) : u (B.rev v) = u v := by simp [u, B.invol v, add_comm]
  obtain ⟨v, hv⟩ := ho u hc ht he
  change s.field v + s.field (B.rev v) = 0 at hv
  have hn : s.field v ≠ 0 := by
    intro hz
    have h1 : v = s.hole := Classical.byContradiction fun h => s.nonzero _ h hz
    have h2 : s.field (B.rev v) = 0 := by simpa [hz] using hv
    exact s.nonzero _ (by rw [← h1]; exact B.free v) h2
  refine ⟨v, s.field v, hn, s.member v, ?_⟩
  rw [eq_neg_of_add_eq_zero_left hv]
  exact (F _).neg_mem (s.member _)

/-- The symmetric form Q(v,t) is represented by its quadratic function.
No eigenbasis is chosen across a multiple crossing. -/
structure Pencil (B : Directions S E) (d : ℕ) where
  Q : S → ℝ → E → ℝ
  increasing : ∀ v a, Monotone fun t => Q v t a
  reverse : ∀ v t a, Q (B.rev v) t a = -Q v (-t) a
  τ : S → Fin d → ℝ
  ordered : ∀ v, Monotone (τ v)
  flip_times : ∀ v i, τ (B.rev v) i = -τ v i.rev
  times_cont : ∀ i, Continuous fun v => τ v i

namespace Pencil
variable {d : ℕ} (P : Pencil B d)

/-- Standard spectral selection on a continuous positive-rank spectral
bundle, restricted to the strict positive cone. -/
def PositiveSection (s : S → ℝ) : Prop :=
  ∃ F : S → Submodule ℝ E, Nonempty (Section B F) ∧
    ∀ v a, a ∈ F v → a ≠ 0 → 0 < P.Q v (s v) a

theorem no_section (ho : EvenObstruction B) (s : S → ℝ)
    (hs : ∀ v, s v ≤ -s (B.rev v)) : ¬ P.PositiveSection s := by
  rintro ⟨F, ⟨u⟩, h⟩
  obtain ⟨v, a, hn, h1, h2⟩ := antipodal_intersection ho F u
  have hp := h v a h1 hn
  have hm := h _ a h2 hn
  rw [P.reverse] at hm
  exact (not_lt_of_ge ((P.increasing v a (hs v)).trans (neg_pos.mp hm).le)) hp

/-- The spectral theorem for a continuous family of symmetric forms
with a fixed gap in its ordered crossing list. -/
def Selection : Prop :=
  ∀ (i j : Fin d), i.val + 1 = j.val → ∀ s : S → ℝ, Continuous s →
    (∀ v, P.τ v i < s v ∧ s v < P.τ v j) → P.PositiveSection s

theorem lower_crossing (ho : EvenObstruction B) (sel : P.Selection)
    (i j : Fin d) (hij : i.val + 1 = j.val) (hl : i ≤ j.rev) :
    ∃ v, P.τ v i = P.τ v j := by
  by_contra! h
  let s := fun v => (P.τ v i + P.τ v j)/2
  have hs : Continuous s := ((P.times_cont i).add (P.times_cont j)).div_const _
  have hm (v : S) : s v ≤ -s (B.rev v) := by
    unfold s
    rw [P.flip_times, P.flip_times]
    linarith [P.ordered v hl, P.ordered v (Fin.le_rev_iff.mp hl)]
  apply P.no_section ho s hm
  apply sel i j hij s hs
  intro v
  have ht := lt_of_le_of_ne (P.ordered v (show i ≤ j by omega)) (h v)
  unfold s
  exact ⟨by linarith, by linarith⟩

/-- Every adjacent pair meets somewhere on the sphere. The meeting
direction is allowed to depend on the index. -/
theorem crossing (ho : EvenObstruction B) (sel : P.Selection)
    (i j : Fin d) (hij : i.val + 1 = j.val) :
    ∃ v, P.τ v i = P.τ v j := by
  rcases le_total i j.rev with hl | hu
  · exact P.lower_crossing ho sel i j hij hl
  have hji : j.rev.val + 1 = i.rev.val := by simp only [Fin.val_rev]; omega
  obtain ⟨v, hv⟩ := P.lower_crossing ho sel j.rev i.rev hji (by simpa using hu)
  exact ⟨B.rev v, by rw [P.flip_times, P.flip_times, hv]⟩

/-- At time zero, positive inertia constant on the sphere would supply
a continuous positive spectral subbundle. Reversal also eliminates the
negative inertia. -/
theorem zero_form (ho : EvenObstruction B)
    (spectral : (∃ v a, 0 < P.Q v 0 a) → P.PositiveSection (fun _ => 0)) :
    ∀ v a, P.Q v 0 a = 0 := by
  have h : ¬ ∃ v a, 0 < P.Q v 0 a := fun hp =>
    P.no_section ho _ (by simp) (spectral hp)
  push Not at h
  intro v a
  have hm := h (B.rev v) a
  rw [P.reverse, neg_zero] at hm
  exact le_antisymm (h v a) (neg_nonpos.mp hm)

end Pencil
end Crossing

end MarkedFibres
