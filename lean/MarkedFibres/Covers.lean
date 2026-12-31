-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common parametrization of lifted geodesics

Pull each lifted geodesic flow back along its normalized time conjugacy.
The projections to the different covers are then maps on the same space S.
Only the time, reversal and deck transformations used in the proof are recorded.
-/

@[expose] public section
noncomputable section
namespace MarkedFibres

/-- Time shifts, velocity reversal, and the shared marking on the direction space. -/
structure Motion (Γ S : Type) where
  flow : ℝ → S → S
  zero : ∀ v, flow 0 v = v
  flip : S → S
  invol : Function.Involutive flip
  deck : Γ → S → S

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S}

/-- The metric information on one cover. The last field expresses the existence
of a unit-speed line through any ordered pair of points. -/
structure Cover (A : Motion Γ S) where
  X : Type
  [metric : MetricSpace X]
  foot : S → X
  deck : Γ → X → X
  equivariant : ∀ g v, foot (A.deck g v) = deck g (foot v)
  isom : ∀ g, Isometry (deck g)
  connected : ∀ x, IsPreconnected {v | foot v = x}
  reverse : ∀ t v, foot (A.flow t (A.flip v)) = foot (A.flow (-t) v)
  line : ∀ v s t, dist (foot (A.flow s v)) (foot (A.flow t v)) = |s - t|
  join : ∀ x y, ∃ v t, foot v = x ∧ foot (A.flow t v) = y

attribute [instance] Cover.metric

namespace Cover
variable (P Q : Cover A)

/-- The ray at an integer time, for passage to the boundary. -/
def ray (v : S) (n : ℕ) : P.X := P.foot (A.flow n v)

@[simp] theorem flip_foot (v : S) : P.foot (A.flip v) = P.foot v := by
  simpa only [A.zero, neg_zero] using P.reverse 0 v

@[simp] theorem ray_zero (v : S) : P.ray v 0 = P.foot v := by
  simp only [ray, Nat.cast_zero, A.zero]

@[simp] theorem dist_ray (v : S) (n : ℕ) : dist (P.foot v) (P.ray v n) = n := by
  simpa [ray, A.zero] using P.line v 0 n

theorem dist_ray_le (v : S) {n m : ℕ} (hn : n ≤ m) :
    dist (P.ray v n) (P.ray v m) = (m : ℝ) - n := by
  have h : (n : ℝ) ≤ m := by exact_mod_cast hn
  rw [ray, ray, P.line, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

theorem opposite (v : S) (n : ℕ) :
    dist (P.ray v n) (P.ray (A.flip v) n) = 2 * (n : ℝ) := by
  rw [ray, ray, P.reverse, P.line, sub_neg_eq_add, abs_of_nonneg (by positivity)]
  ring

theorem onto : Function.Surjective P.foot := by
  intro x
  obtain ⟨v, _, hv, _⟩ := P.join x x
  exact ⟨v, hv⟩

/-- Bound on all lifted projected fibres of the correspondence P to Q. -/
def Fibres (H : ℝ) : Prop :=
  ∀ v w, P.foot v = P.foot w → dist (Q.foot v) (Q.foot w) ≤ H

/-- Every point has a deck translate in the given closed ball. -/
def Representatives (z : P.X) (D : ℝ) : Prop :=
  ∀ x, ∃ g, dist z (P.deck g x) ≤ D

def Equivariant (f : P.X → Q.X) : Prop :=
  ∀ g x, f (P.deck g x) = Q.deck g (f x)

/-- The isometry implements the correspondence on every direction. -/
def Descends : Prop :=
  ∃ f : P.X → Q.X, Isometry f ∧ Function.Surjective f ∧ P.Equivariant Q f ∧
    ∀ v, f (P.foot v) = Q.foot v

/-- The labelled isometry relation, independent of the chosen correspondence. -/
def MarkedIsometric : Prop :=
  ∃ f : P.X → Q.X, Isometry f ∧ Function.Surjective f ∧ P.Equivariant Q f

theorem marked_of_descends (h : P.Descends Q) : P.MarkedIsometric Q := by
  obtain ⟨f, hi, hs, he, _⟩ := h
  exact ⟨f, hi, hs, he⟩

/-- A line through two source points gives a pair of corresponding feet at
the exact source distance. Changing each choice of foot costs at most H. -/
theorem two_foot {H : ℝ} (h : P.Fibres Q H) (v w : S) :
    |dist (Q.foot v) (Q.foot w) - dist (P.foot v) (P.foot w)| ≤ 2 * H := by
  obtain ⟨u, t, hu, ht⟩ := P.join (P.foot v) (P.foot w)
  have he : dist (Q.foot u) (Q.foot (A.flow t u)) = dist (P.foot v) (P.foot w) := by
    rw [← hu, ← ht]
    simpa only [A.zero] using (Q.line u 0 t).trans (P.line u 0 t).symm
  have hd := dist_dist_dist_le (Q.foot v) (Q.foot w) (Q.foot u) (Q.foot (A.flow t u))
  rw [Real.dist_eq, he] at hd
  exact hd.trans ((add_le_add (h v u hu.symm) (h w _ ht.symm)).trans_eq (two_mul H).symm)

theorem upper {H : ℝ} (h : P.Fibres Q H) (v w : S) :
    dist (Q.foot v) (Q.foot w) ≤ dist (P.foot v) (P.foot w) + 2 * H := by
  linarith [(abs_le.mp (P.two_foot Q h v w)).2]

theorem descends_iff : P.Descends Q ↔ P.Fibres Q 0 := by
  constructor
  · rintro ⟨f, _, _, _, hf⟩ v w hvw
    rw [← hf, ← hf, hvw, dist_self]
  intro h
  obtain ⟨s, hs⟩ := P.onto.hasRightInverse
  let f := fun x => Q.foot (s x)
  have hf (v : S) : f (P.foot v) = Q.foot v :=
    dist_le_zero.mp (h _ _ (hs (P.foot v)))
  refine ⟨f, isometry_iff_dist_eq.mpr ?_, ?_, ?_, hf⟩
  · intro x y
    have hu := P.two_foot Q h (s x) (s y)
    rw [hs x, hs y, mul_zero, abs_nonpos_iff, sub_eq_zero] at hu
    exact hu
  · intro y
    obtain ⟨v, rfl⟩ := Q.onto y
    exact ⟨_, hf v⟩
  · intro g x
    obtain ⟨v, rfl⟩ := P.onto x
    rw [← P.equivariant, hf, hf, Q.equivariant]

theorem move_representatives {H D : ℝ} (h : P.Fibres Q H) (v : S)
    (hD : P.Representatives (P.foot v) D) : Q.Representatives (Q.foot v) (D + 2*H) := by
  intro y
  obtain ⟨w, rfl⟩ := Q.onto y
  obtain ⟨g, hg⟩ := hD (P.foot w)
  refine ⟨g, ?_⟩
  rw [← Q.equivariant]
  rw [← P.equivariant] at hg
  exact (P.upper Q h v _).trans (add_le_add_left hg _)

theorem all_fibres_of_representatives {δ D : ℝ} {z : P.X} (hD : P.Representatives z D)
    (test : ∀ x, dist z x ≤ D → ∀ v w, P.foot v = x → P.foot w = x →
      dist (Q.foot v) (Q.foot w) ≤ δ) : P.Fibres Q δ := by
  intro v w hvw
  obtain ⟨g, hg⟩ := hD (P.foot v)
  have ht := test _ hg (A.deck g v) (A.deck g w) (P.equivariant _ _)
    (by rw [P.equivariant, hvw])
  rwa [Q.equivariant, Q.equivariant, (Q.isom g).dist_eq] at ht

end Cover
end MarkedFibres
