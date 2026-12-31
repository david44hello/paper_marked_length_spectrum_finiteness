-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Counting
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! # Obtaining uniformly bounded nets from ball-volume comparison -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

open MeasureTheory Set
open scoped ENNReal

/-- Only the ordinary lower and upper comparison volumes are inputs. -/
structure VolumeBounds (lo hi : ℝ → ℝ) where
  [meas : MeasurableSpace P.X]
  [borel : BorelSpace P.X]
  vol : Measure P.X
  finite : ∀ x t, vol (ball x t) ≠ ∞
  lower : ∀ x t, 0 < t → lo t ≤ vol.real (ball x t)
  upper : ∀ x t, 0 < t → vol.real (ball x t) ≤ hi t

def packingSize (lo hi : ℝ → ℝ) (R r : ℝ) : ℕ :=
  ⌊hi (R+1) / lo (r/2)⌋₊

variable {P} {lo hi : ℝ → ℝ} {R r : ℝ} {o : P.X}

/-- A finite set of r-separated points inside a ball. -/
def Packed (o : P.X) (R r : ℝ) (s : Finset P.X) : Prop :=
  (∀ x ∈ s, dist o x ≤ R) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r < dist x y

theorem packed_card (V : P.VolumeBounds lo hi) (hR : 0 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1)
    (hl : 0 < lo (r/2)) {s : Finset P.X} (hs : Packed (P := P) o R r s) :
    s.card ≤ packingSize lo hi R r := by
  let mX := V.meas
  let bX := V.borel
  let b := fun x : P.X => ball x (r/2)
  have hd : PairwiseDisjoint (s : Set P.X) b := by
    intro x hx y hy hne
    apply ball_disjoint_ball
    linarith [hs.2 x hx y hy hne]
  have hsub : (⋃ x ∈ s, b x) ⊆ ball o (R+1) := by
    intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp hy
    obtain ⟨hx', hy'⟩ := mem_iUnion.mp hx
    have hm : dist y x < r/2 := mem_ball.mp hy'
    exact mem_ball.mpr (by linarith [dist_triangle_right y o x, hs.1 x hx'])
  have hc : (s.card : ℝ) * lo (r/2) ≤ hi (R+1) := calc
    _ = ∑ _x ∈ s, lo (r/2) := by simp
    _ ≤ ∑ x ∈ s, V.vol.real (b x) :=
      Finset.sum_le_sum (fun x _ => V.lower x _ (half_pos hr))
    _ = V.vol.real (⋃ x ∈ s, b x) :=
      (measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball) (fun x _ => V.finite x _)).symm
    _ ≤ V.vol.real (ball o (R+1)) := measureReal_mono hsub (V.finite _ _)
    _ ≤ hi (R+1) := V.upper _ _ (by positivity)
  exact Nat.le_floor ((le_div_iff₀ hl).mpr hc)

theorem maximal_packing {m : ℕ} (hr : 0 ≤ r)
    (bound : ∀ s : Finset P.X, Packed (P := P) o R r s → s.card ≤ m) :
    ∃ s : Finset P.X, Packed (P := P) o R r s ∧
      ∀ x, dist o x ≤ R → ∃ y ∈ s, dist x y ≤ r := by
  classical
  let ok := fun n : ℕ => ∃ s : Finset P.X, Packed (P := P) o R r s ∧ s.card = n
  have h0 : ok 0 := ⟨∅, by simp [Packed]⟩
  obtain ⟨s, hs, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le m) h0
  refine ⟨s, hs, fun x hx => ?_⟩
  by_contra! hfar
  have hnew : Packed (P := P) o R r (insert x s) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      exact hs.1 _ hy
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with heqa | ha' <;>
        rcases Finset.mem_insert.mp hb with heqb | hb'
      · exact (hab (heqa.trans heqb.symm)).elim
      · rw [heqa]
        exact hfar _ hb'
      · rw [heqb, dist_comm]
        exact hfar _ ha'
      · exact hs.2 _ ha' _ hb' hab
  have hne : x ∉ s := by
    intro hxs
    have hxx := hfar x hxs
    rw [dist_self] at hxx
    exact (not_lt_of_ge hr) hxx
  have hle := Nat.le_findGreatest (bound _ hnew)
    (show ok (insert x s).card from ⟨_, hnew, rfl⟩)
  rw [Finset.card_insert_of_notMem hne, hcard] at hle
  exact (Nat.not_succ_le_self _ hle)

/-- Pad an enumerated net to its uniform size, using the centre for extra
indices. This avoids comparing two dependent cardinalities. -/
theorem padded {m : ℕ} {s : Finset P.X} {z : S} (hR : 0 ≤ R)
    (hs : Packed (P := P) (P.foot z) R r s) (hm : s.card ≤ m)
    (hd : ∀ x, dist (P.foot z) x ≤ R → ∃ y ∈ s, dist x y ≤ r) :
    Nonempty (P.Net z R r m) := by
  classical
  obtain ⟨lift, hl⟩ := P.onto.hasRightInverse
  let e := Fintype.equivFinOfCardEq (show Fintype.card s = s.card by simp)
  let pt := fun i : Fin m =>
    if h : i.val < s.card then lift (e.symm ⟨i.val, h⟩).val else z
  refine ⟨⟨pt, ?_, ?_⟩⟩
  · intro i
    unfold pt
    split
    · rw [hl _]
      exact hs.1 _ (Subtype.property _)
    simpa using hR
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hd x hx
    let j := e ⟨y, hy⟩
    refine ⟨⟨j.val, j.isLt.trans_le hm⟩, ?_⟩
    change dist x (P.foot (if h : j.val < s.card then lift (e.symm ⟨j.val, h⟩).val else z)) ≤ r
    rw [dite_eq_left j.isLt, hl _]
    simpa [j] using hxy

theorem VolumeBounds.nets (V : P.VolumeBounds lo hi) (hl : ∀ t, 0 < t → 0 < lo t)
    (z : S) : P.HasNets z (packingSize lo hi) := by
  intro R hR r hr hr1
  have hb (s : Finset P.X) (hs : Packed (P := P) (P.foot z) R r s) :=
    packed_card V hR hr hr1 (hl _ (half_pos hr)) hs
  obtain ⟨s, hs, hd⟩ := maximal_packing hr.le hb
  exact padded hR hs (hb _ hs) hd

end Cover
end MarkedFibres
