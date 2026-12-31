-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Neighbourhood
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # Finite tables of labelled distances on a ball -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

/-- Points carry arbitrary directions so their images in the reference
cover can be read without any choice of inverse to the foot map.
An ordered net can be padded by repeating a point. -/
structure Net (z : S) (R τ : ℝ) (m : ℕ) where
  point : Fin m → S
  inside : ∀ a, dist (P.foot z) (P.foot (point a)) ≤ R
  dense : ∀ x, dist (P.foot z) x ≤ R → ∃ a, dist x (P.foot (point a)) ≤ τ

/-- Ordered labels and the square table of quantized distances. -/
abbrev Table (R τ : ℝ) (m k : ℕ) :=
  (Fin m → Fin k) × (Fin m → Fin m → Fin (⌊(2 * R) / τ⌋₊ + 1))

/-- The two estimates needed from matching the two tables. -/
structure ApproxOn (z : S) (R τ K : ℝ) (f : P.X → Q.X) : Prop where
  close : ∀ v, dist (P.foot z) (P.foot v) ≤ R → dist (f (P.foot v)) (Q.foot v) ≤ K
  error : ∀ x y, dist (P.foot z) x ≤ R → dist (P.foot z) y ≤ R →
    |dist (f x) (f y) - dist x y| ≤ 3 * τ

variable {P Q} {z : S} {R τ H : ℝ} {m k : ℕ}

theorem same_bin {a b : ℝ} (ht : 0 < τ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a/τ⌋₊ = ⌊b/τ⌋₊) : |a-b| ≤ τ := by
  have ha' := Nat.floor_le (div_nonneg ha ht.le)
  have hb' := Nat.floor_le (div_nonneg hb ht.le)
  have hta := Nat.lt_floor_add_one (a/τ)
  have htb := Nat.lt_floor_add_one (b/τ)
  rw [h] at ha' hta
  have hdiv : |a-b| / τ ≤ 1 := by
    rw [show |a-b| / τ = |(a-b)/τ| by rw [abs_div, abs_of_pos ht], sub_div]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [one_mul] using (div_le_iff₀ ht).mp hdiv

namespace Net
variable (N : P.Net z R τ m)

theorem exists_selector (hR : 0 ≤ R) :
    ∃ s : P.X → Fin m, ∀ x, dist (P.foot z) x ≤ R → dist x (P.foot (N.point (s x))) ≤ τ := by
  have h (x : P.X) : ∃ i, dist (P.foot z) x ≤ R → dist x (P.foot (N.point i)) ≤ τ := by
    by_cases hx : dist (P.foot z) x ≤ R
    · obtain ⟨i, hi⟩ := N.dense x hx
      exact ⟨i, fun _ => hi⟩
    · obtain ⟨i, _⟩ := N.dense (P.foot z) (by simpa using hR)
      exact ⟨i, fun hx' => False.elim (hx hx')⟩
  choose s hs using h
  exact ⟨s, hs⟩

theorem between (a b : Fin m) : dist (P.foot (N.point a)) (P.foot (N.point b)) ≤ 2*R := by
  linarith [dist_triangle_left (P.foot (N.point a)) (P.foot (N.point b)) (P.foot z),
    N.inside a, N.inside b]

def record (ht : 0 < τ) (labels : Fin m → Fin k) : Table R τ m k :=
  (labels, fun a b =>
    ⟨⌊dist (P.foot (N.point a)) (P.foot (N.point b)) / τ⌋₊,
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (N.between a b) ht.le))⟩)

variable {W : Cover A} (B : W.Net z (R+2*H) 1 k)

/-- Label a direction by a nearby point of the fixed reference net. -/
def label (href : P.Fibres W H) (a : Fin m) : Fin k :=
  (B.dense (W.foot (N.point a))
    ((P.upper W href z (N.point a)).trans (add_le_add_left (N.inside a) _))).choose

theorem label_close (href : P.Fibres W H) (a : Fin m) :
    dist (W.foot (N.point a)) (W.foot (B.point (N.label B href a))) ≤ 1 :=
  (B.dense (W.foot (N.point a))
    ((P.upper W href z (N.point a)).trans (add_le_add_left (N.inside a) _))).choose_spec

variable (M : Q.Net z R τ m)

/-- The common parameter for the lifted directions saves one H in the
paper's bound. The chosen direction at the source net point can be used
in both applications of the two-foot estimate. -/
theorem mate (hp : P.Fibres W H) (hq : Q.Fibres W H) (hback : W.Fibres Q H)
    (hl : N.label B hp = M.label B hq) (a : Fin m) :
    dist (Q.foot (N.point a)) (Q.foot (M.point a)) ≤ 2 + 2 * H := by
  have h1 := N.label_close B hp a
  rw [hl] at h1
  have h2 := M.label_close B hq a
  have h3 := dist_triangle_right (W.foot (N.point a)) (W.foot (M.point a))
    (W.foot (B.point (M.label B hq a)))
  linarith [W.upper Q hback (N.point a) (M.point a)]

theorem record_dist (ht : 0 < τ) {l r : Fin m → Fin k} (he : N.record ht l = M.record ht r)
    (a b : Fin m) :
    |dist (Q.foot (M.point a)) (Q.foot (M.point b)) -
      dist (P.foot (N.point a)) (P.foot (N.point b))| ≤ τ := by
  apply same_bin ht dist_nonneg dist_nonneg
  exact congrArg (fun t : Table R τ m k => (t.2 a b).val) he.symm

theorem match_table (hR : 0 ≤ R) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hp : P.Fibres W H) (hq : Q.Fibres W H) (hback : W.Fibres Q H) (hpq : P.Fibres Q H)
    (he : N.record ht (N.label B hp) = M.record ht (M.label B hq)) :
    ∃ f, P.ApproxOn Q z R τ (3 + 4*H) f := by
  obtain ⟨s, hs⟩ := N.exists_selector hR
  refine ⟨fun x => Q.foot (M.point (s x)), ?_, ?_⟩
  · intro v hv
    let a := s (P.foot v)
    have hma := N.mate B M hp hq hback (congrArg Prod.fst he) a
    have h1 := P.upper Q hpq v (N.point a)
    have h2 : dist (P.foot v) (P.foot (N.point a)) ≤ τ := hs _ hv
    rw [dist_comm]
    apply (dist_triangle _ (Q.foot (N.point a)) _).trans
    change dist (Q.foot v) (Q.foot (N.point a)) +
      dist (Q.foot (N.point a)) (Q.foot (M.point a)) ≤ _
    linarith
  · intro x y hx hy
    have hd := dist_dist_dist_le x y (P.foot (N.point (s x))) (P.foot (N.point (s y)))
    rw [Real.dist_eq, abs_le] at hd
    obtain ⟨hl, hu⟩ := abs_le.mp (N.record_dist M ht he (s x) (s y))
    exact abs_le.mpr ⟨by linarith [hs x hx, hs y hy], by linarith [hs x hx, hs y hy]⟩
end Net

end Cover
end MarkedFibres
