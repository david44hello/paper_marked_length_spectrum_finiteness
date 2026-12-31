-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Visual radius and density of large projected fibres -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

/-- The possible Busemann shifts at a fixed source point. -/
def shifts (x : P.X) (o : Q.X) : Set ℝ :=
  Q.shift o '' {v | P.foot v = x}

def radiusAt (x : P.X) (o : Q.X) : ℝ := sSup (P.shifts Q x o)

/-- The infimum needs no continuous choice of a minimizing pole. -/
def radius (x : P.X) : ℝ := ⨅ o : Q.X, P.radiusAt Q x o

def DenseLarge (δ D : ℝ) : Prop :=
  ∀ x : P.X, ∃ v w : S, P.foot v = P.foot w ∧ δ < dist (Q.foot v) (Q.foot w) ∧
    dist x (P.foot v) ≤ D

def OrbitBound (D : ℝ) : Prop :=
  ∀ x y : P.X, ∃ g : Γ, dist x (P.deck g y) ≤ D

theorem shift_le (o : P.X) (v : S) : P.shift o v ≤ dist o (P.foot v) := by
  refine le_of_tendsto (P.shift_limit o v) (Eventually.of_forall fun n => ?_)
  have ht := dist_triangle o (P.foot v) (P.ray v n)
  rw [P.dist_ray] at ht
  linarith

variable {P Q} {H δ D : ℝ}

theorem Fibres.bdd (h : P.Fibres Q H) (x : P.X) (o : Q.X) :
    BddAbove (P.shifts Q x o) := by
  obtain ⟨u, rfl⟩ := P.onto x
  refine ⟨dist o (Q.foot u) + H, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  apply (Q.shift_le _ _).trans
  exact (dist_triangle _ _ _).trans (add_le_add_right (h u v (Eq.symm hv)) _)

theorem Fibres.shift_bound (h : P.Fibres Q H) (o : Q.X) {v : S} {x : P.X}
    (hv : P.foot v = x) : Q.shift o v ≤ P.radiusAt Q x o :=
  le_csSup (h.bdd x o) ⟨v, hv, rfl⟩

theorem Fibres.radiusAt_nonneg (h : P.Fibres Q H) (x : P.X) (o : Q.X) :
    0 ≤ P.radiusAt Q x o := by
  obtain ⟨v, rfl⟩ := P.onto x
  linarith only [Q.shifts_nonneg o v, h.shift_bound o (rfl : P.foot v = _),
    h.shift_bound o (P.flip_foot v)]

theorem Fibres.radius_nonneg (h : P.Fibres Q H) (x : P.X) : 0 ≤ P.radius Q x := by
  obtain ⟨v, _⟩ := P.onto x
  have : Nonempty Q.X := ⟨Q.foot v⟩
  exact le_ciInf (h.radiusAt_nonneg x)

theorem Fibres.radius_le (h : P.Fibres Q H) (x : P.X) (o : Q.X) :
    P.radius Q x ≤ P.radiusAt Q x o :=
  ciInf_le (show BddBelow (Set.range (P.radiusAt Q x)) from
    ⟨0, by rintro _ ⟨y,rfl⟩; exact h.radiusAt_nonneg x y⟩) o

theorem Fibres.radius_upper (h : P.Fibres Q H) (x : P.X) : P.radius Q x ≤ H := by
  obtain ⟨v, rfl⟩ := P.onto x
  apply (h.radius_le _ (Q.foot v)).trans
  apply csSup_le (show (P.shifts Q (P.foot v) (Q.foot v)).Nonempty from
    ⟨_, v, rfl, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact (Q.shift_le _ _).trans (h v w (Eq.symm hw))

theorem Fibres.truncate (h : P.Fibres Q H) (hh : 1 ≤ H) (x : P.X) (o : Q.X) :
    P.radius Q x / H ≤ min 1 (P.radiusAt Q x o) := by
  have hp : 0 < H := by linarith
  refine le_min ((div_le_one hp).mpr (h.radius_upper x)) ((div_le_iff₀ hp).mpr ?_)
  exact (h.radius_le _ _).trans (le_mul_of_one_le_right (h.radiusAt_nonneg _ _) hh)

theorem Fibres.pole_distance (h : P.Fibres Q H) (hm : Q.Midpoint) (o : Q.X)
    {v : S} {x : P.X} (hv : P.foot v = x) :
    cosh (dist o (Q.foot v)) ≤ exp (P.radiusAt Q x o) := by
  have hs := exp_le_exp.mpr (h.shift_bound o hv)
  have ht := exp_le_exp.mpr (h.shift_bound o ((P.flip_foot v).trans hv))
  linarith only [Q.pole hm o v, hs, ht]

theorem Fibres.large_radius (h : P.Fibres Q H) (hm : Q.Midpoint) (hd : 0 < δ)
    {v w : S} (he : P.foot v = P.foot w) (hl : δ < dist (Q.foot v) (Q.foot w)) :
    log (cosh (δ/2)) ≤ P.radius Q (P.foot v) := by
  have : Nonempty Q.X := ⟨Q.foot v⟩
  apply le_ciInf
  intro o
  apply exp_le_exp.mp
  rw [exp_log (cosh_pos _)]
  have hc (u : S) (hu : P.foot u = P.foot v) (hdu : δ/2 ≤ dist o (Q.foot u)) :
      cosh (δ/2) ≤ exp (P.radiusAt Q (P.foot v) o) := by
    apply le_trans _ (h.pole_distance hm o hu)
    exact cosh_le_cosh.mpr (by rwa [abs_of_pos (half_pos hd), abs_of_nonneg dist_nonneg])
  by_cases hx : δ/2 ≤ dist o (Q.foot v)
  · exact hc v rfl hx
  exact hc w he.symm (by linarith [dist_triangle_left (Q.foot v) (Q.foot w) o])

/-- Changing the cover costs twice the bound in the source-to-target direction. -/
theorem OrbitBound.transfer (ho : P.OrbitBound D) (hf : P.Fibres Q H) :
    Q.OrbitBound (D+2*H) := by
  intro x y
  obtain ⟨v, rfl⟩ := Q.onto x
  exact P.move_representatives Q hf v (ho _) y

theorem dense_of_failure (ho : P.OrbitBound D) (hr : P.Criterion Q δ)
    (hn : ¬ P.MarkedIsometric Q) : P.DenseLarge Q δ D := by
  have h : ¬ P.Fibres Q δ := fun h => hn (P.marked_of_descends Q (hr h))
  unfold Fibres at h
  push Not at h
  obtain ⟨v, w, hvw, hd⟩ := h
  intro x
  obtain ⟨g, hg⟩ := ho x (P.foot v)
  refine ⟨A.deck g v, A.deck g w, ?_, ?_, ?_⟩
  · rw [P.equivariant, P.equivariant, hvw]
  · rwa [Q.equivariant, Q.equivariant, (Q.isom g).dist_eq]
  rwa [P.equivariant]

theorem dense_either (hH : 0 ≤ H) (hf : P.Fibres Q H) (ho : P.OrbitBound D ∨ Q.OrbitBound D)
    (hr : P.Criterion Q δ) (hn : ¬ P.MarkedIsometric Q) : P.DenseLarge Q δ (D+2*H) := by
  apply dense_of_failure _ hr hn
  rcases ho with hs | ht
  · intro x y
    obtain ⟨g, hg⟩ := hs x y
    exact ⟨g, hg.trans (le_add_of_nonneg_right (by positivity))⟩
  intro x y
  obtain ⟨v, rfl⟩ := P.onto x
  obtain ⟨w, rfl⟩ := P.onto y
  obtain ⟨g, hg⟩ := ht (Q.foot v) (Q.foot w)
  rw [← Q.equivariant] at hg
  refine ⟨g, ?_⟩
  rw [← P.equivariant]
  linarith [(abs_le.mp (P.two_foot Q hf v (A.deck g w))).1]

end Cover
end MarkedFibres
