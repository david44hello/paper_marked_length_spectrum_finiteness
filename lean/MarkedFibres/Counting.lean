-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Tables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # From a finite ball to an upper bound on marked realizations -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

variable {P Q} {D H K τ δ : ℝ} {n : ℕ} {z : S} {f : P.X → Q.X}

/-- The radius-n ray segment stays in the enlarged ball. -/
theorem in_enlargement {v : S} (hx : dist (P.foot z) (P.foot v) ≤ D) (n : ℕ) :
    dist (P.foot z) (P.ray v n) ≤ D + (n : ℝ) := by
  linarith [dist_triangle (P.foot z) (P.foot v) (P.ray v n), P.dist_ray v n]

theorem ApproxOn.test (h : P.ApproxOn Q z (D+(n : ℝ)) τ K f) (hs : Q.Strong) (ht : 0 < τ)
    {x : P.X} (hx : dist (P.foot z) x ≤ D) :
    P.ErrorAt Q x (f x) (2 * exp (2*K - n) + 9*τ/2) := by
  intro v w hv hw
  have hv' : dist (P.foot z) (P.foot v) ≤ D := by rwa [hv]
  have hw' : dist (P.foot z) (P.foot w) ≤ D := by rwa [hw]
  have hx' : dist (P.foot z) x ≤ D + n := hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ha := in_enlargement hv' n
  have hb := in_enlargement hw' n
  have hc : P.kernel x (P.ray v n) (P.ray w n) ≤
      Q.kernel (f x) (f (P.ray v n)) (f (P.ray w n)) + 3*(3*τ)/2 := by
    apply P.three_distances Q (by positivity)
    · linarith [(abs_le.mp (h.error _ _ hx' ha)).2]
    · linarith [(abs_le.mp (h.error _ _ hx' hb)).2]
    · linarith [(abs_le.mp (h.error _ _ ha hb)).1]
  have hvk := h.close v (by rwa [hv])
  have hwk := h.close w (by rwa [hw])
  rw [hv] at hvk
  rw [hw] at hwk
  have he : Q.kernel (f x) (f (P.ray v n)) (f (P.ray w n)) ≤
      Q.visual (f x) v w + 2 * exp (2*K - n) := Q.boundary_lower hs hvk hwk (n := n)
    (h.close (A.flow n v) ha) (h.close (A.flow n w) hb)
  linarith only [P.sep_le_kernel x v w hv hw n, hc, he]

theorem choose_net_scale (K : ℝ) {β : ℝ} (hb : 0 < β) :
    ∃ n : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 2 * exp (2*K - n) + 9*τ/2 ≤ β := by
  obtain ⟨n, hn⟩ := ((decay (2*K)).eventually (gt_mem_nhds
    (show 0 < β/4 by positivity))).exists
  refine ⟨n, min 1 (β/9), by positivity, min_le_left _ _, ?_⟩
  linarith [min_le_right (1 : ℝ) (β/9)]

/-- A local approximation suffices for a global conclusion. No extension
of the approximation to a quasi-isometry is required. -/
theorem ApproxOn.rigid (h : P.ApproxOn Q z (D+(n : ℝ)) τ K f) (hc : P.Comparison Q H)
    (hD : P.Representatives (P.foot z) D) (hi : P.Criterion Q δ) (hd : 0 < δ)
    (ht : 0 < τ) (hs : 2 * exp (2*K - n) + 9*τ/2 ≤ tolerance δ) :
    P.MarkedIsometric Q := by
  apply P.marked_of_descends Q
  apply hi
  apply P.all_fibres_of_representatives Q hD
  intro x hx
  exact (h.test hc.strong ht hx).diameter hc hd hs

/-- The volume comparison input will supply these net sizes. -/
def HasNets (W : Cover A) (z : S) (N : ℝ → ℝ → ℕ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ r : ℝ, 0 < r → r ≤ 1 → Nonempty (W.Net z R r (N R r))

/-- Dimension and curvature enter only through H, δ and the packing
function N. In particular the bound is chosen before the marking group,
the spectrum, the reference realization and the index type. -/
theorem count (N : ℝ → ℝ → ℕ) (hD : 0 ≤ D) (hH : 0 ≤ H) (hd : 0 < δ) :
    ∃ b : ℕ, ∀ {G U : Type} {I : Type*} [TopologicalSpace U] {T : Motion G U}
      (z₀ : U) (W : Cover T) (X : I → Cover T),
      W.Representatives (W.foot z₀) D → W.HasNets z₀ N →
      (∀ i, (X i).HasNets z₀ N) →
      (∀ i, W.Fibres (X i) H) → (∀ i, (X i).Fibres W H) →
      (∀ i j, i ≠ j → (X i).Comparison (X j) H) →
      (∀ i j, i ≠ j → (X i).Criterion (X j) δ) →
      (∀ i j, (X i).MarkedIsometric (X j) → i = j) →
      Finite I ∧ Nat.card I ≤ b := by
  classical
  obtain ⟨r, t, ht, ht1, herr⟩ := choose_net_scale (3+4*H) (tolerance_pos hd)
  let R := D + 2*H + r
  let m := N R t
  let k := N (R+2*H) 1
  refine ⟨Nat.card (Table R t m k), ?_⟩
  intro G U I _ T z₀ W X horbit href hnets hout hin hc hi hsep
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨B⟩ := href (R+2*H) (by positivity) 1 zero_lt_one le_rfl
  let L (i : I) : (X i).Net z₀ R t m := Classical.choice (hnets i R hR t ht ht1)
  let code (i : I) : Table R t m k := (L i).record ht ((L i).label B (hin i))
  have inj : Function.Injective code := by
    intro i j hij
    by_contra hne
    have hcij := hc i j hne
    have hrep := W.move_representatives (X i) (hout i) z₀ horbit
    obtain ⟨g, hg⟩ := (L i).match_table B (L j) hR ht ht1 (hin i) (hin j)
      (hout j) hcij.diameter hij
    exact hne (hsep i j (hg.rigid (n := r) hcij hrep (hi i j hne) hd ht herr))
  exact ⟨Finite.of_injective code inj, Nat.card_le_card_of_injective code inj⟩

end Cover
end MarkedFibres
