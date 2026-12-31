-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.ThreeRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The kernel comparison for finite triples and quasi-isometric embeddings -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

/-- Scale-independent test required of the uniform small-fibre theorem. -/
def Criterion (δ : ℝ) : Prop := P.Fibres Q δ → P.Descends Q

def Quasi (ε : ℝ) (f : P.X → Q.X) : Prop :=
  ∀ x y, (1+ε)⁻¹ * dist x y - ε ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ (1+ε) * dist x y + ε

def Bilip (ε : ℝ) (f : P.X → Q.X) : Prop :=
  ∀ x y, (1+ε)⁻¹ * dist x y ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ (1+ε) * dist x y

/-- The slope of exp(-u) has magnitude at most one on the positive half-line. -/
theorem exp_error {u v c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (h : v ≤ u+c) :
    exp (-u) ≤ exp (-v) + c := by
  have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (u-v)) (exp_pos (-u)).le
  rw [← exp_add, show -u+(u-v) = -v by ring] at hl
  have hs := mul_le_mul_of_nonneg_left h (exp_pos (-u)).le
  have hb := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hu)) hc
  linarith only [hl, hs, hb]

theorem three_distances {x a b : P.X} {o y z : Q.X} {c : ℝ} (hc : 0 ≤ c)
    (ha : dist o y ≤ dist x a + c) (hb : dist o z ≤ dist x b + c)
    (hab : dist a b ≤ dist y z + c) :
    P.kernel x a b ≤ Q.kernel o y z + 3*c/2 := by
  apply exp_error (gromovProduct_nonneg _ _ _) (by positivity)
  rw [gromovProduct_eq, gromovProduct_eq]
  linarith

variable {P Q} {ε H : ℝ} {f : P.X → Q.X}
namespace Quasi

theorem reverse_error (h : P.Quasi Q ε f) (he : 0 ≤ ε) (x y : P.X) :
    dist x y ≤ dist (f x) (f y) + ε * (dist x y + 1) := by
  have h1 : 1-ε ≤ (1+ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 1+ε)]
    nlinarith [sq_nonneg ε]
  linarith [(h x y).1, mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := x) (y := y))]

theorem tripod (h : P.Quasi Q ε f) (he : 0 ≤ ε) {x : P.X} {v w : S}
    (hv : P.foot v = x) (hw : P.foot w = x) (n : ℕ) :
    P.separation v w ≤ Q.kernel (f x) (f (P.ray v n)) (f (P.ray w n)) +
      3 * (ε * (2*(n : ℝ) + 1)) / 2 := by
  have hv' := P.dist_ray v n
  have hw' := P.dist_ray w n
  rw [hv] at hv'
  rw [hw] at hw'
  apply (P.sep_le_kernel x v w hv hw n).trans
  apply P.three_distances Q (by positivity)
  · nlinarith [(h x (P.ray v n)).2, mul_nonneg he (Nat.cast_nonneg (α := ℝ) n)]
  · nlinarith [(h x (P.ray w n)).2, mul_nonneg he (Nat.cast_nonneg (α := ℝ) n)]
  · have ha := dist_triangle_left (P.ray v n) (P.ray w n) x
    have hb : dist (P.ray v n) (P.ray w n) + 1 ≤ 2*(n : ℝ)+1 := by linarith
    exact (h.reverse_error he _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left hb he) _)

/-- The distance to corresponding feet is bounded, with no continuous lift required. -/
theorem bounded (h : P.Quasi Q ε f) (he : 0 ≤ ε) (heq : P.Equivariant Q f)
    (hH : P.Fibres Q H) (v₀ : S) {D : ℝ} (hD : P.Representatives (P.foot v₀) D) :
    ∃ K : ℝ, ∀ v, dist (f (P.foot v)) (Q.foot v) ≤ K := by
  refine ⟨((1+ε)*D+ε) + dist (f (P.foot v₀)) (Q.foot v₀) + (D+2*H), fun v => ?_⟩
  obtain ⟨g, hg⟩ := hD (P.foot v)
  rw [← P.equivariant] at hg
  rw [← (Q.isom g).dist_eq, ← heq, ← Q.equivariant, ← P.equivariant]
  apply (dist_triangle4 _ (f (P.foot v₀)) (Q.foot v₀) _).trans
  rw [dist_comm (f _) (f (P.foot v₀))]
  have hu := (h (P.foot v₀) (P.foot (A.deck g v))).2
  have hl := P.upper Q hH v₀ (A.deck g v)
  linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+ε by positivity)]

def stepError (n : ℕ) : ℝ := exp (5/2 - (n : ℝ)/2)

theorem shrink (n : ℕ) : 3 * stepError (n+1) ≤ 2 * stepError n := by
  have hs := add_one_le_exp (1/2)
  have hh := mul_le_mul_of_nonneg_left hs (exp_pos (5/2-((n+1 : ℕ) : ℝ)/2)).le
  rw [← exp_add, show 5/2-((n+1 : ℕ) : ℝ)/2 + 1/2 = 5/2-(n : ℝ)/2 by push_cast; ring] at hh
  unfold stepError
  linarith

theorem step (h : P.Quasi Q ε f) (he : ε ≤ 1) (h0 : 0 ≤ ε)
    {x : P.X} {v : S} (hv : P.foot v = x) (n : ℕ) :
    Q.kernel (f x) (f (P.ray v n)) (f (P.ray v (n+1))) ≤ stepError n := by
  have hinv : 1/2 ≤ (1+ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 1+ε)]
    linarith
  have hl (m : ℕ) : (m : ℝ)/2 - 1 ≤ dist (f x) (f (P.ray v m)) := by
    have hh := (h x (P.ray v m)).1
    have hr := P.dist_ray v m
    rw [hv] at hr
    rw [hr] at hh
    linarith [mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) m)]
  have ht := (h (P.ray v n) (P.ray v (n+1))).2
  rw [P.dist_ray_le v (Nat.le_succ _)] at ht
  have hs := hl (n+1)
  push_cast at hs ht
  rw [kernel, stepError, exp_le_exp, gromovProduct_eq]
  linarith [hl n]

/-- Telescope the two ray tails by subtracting a geometric majorant. -/
theorem monotone_adjusted (h : P.Quasi Q ε f) (he : ε ≤ 1) (h0 : 0 ≤ ε)
    (hs : Q.Strong) {x : P.X} {v w : S} (hv : P.foot v = x) (hw : P.foot w = x) :
    Monotone fun n => Q.kernel (f x) (f (P.ray v n)) (f (P.ray w n)) - 6 * stepError n := by
  apply monotone_nat_of_le_succ
  intro n
  have ht := Q.four hs (f x) (f (P.ray v n)) (f (P.ray w n))
    (f (P.ray v (n+1))) (f (P.ray w (n+1)))
  linarith only [ht, h.step he h0 hv n, h.step he h0 hw n, shrink n]

theorem boundary (h : P.Quasi Q ε f) (he : ε ≤ 1) (h0 : 0 ≤ ε)
    (hs : Q.Strong) {K : ℝ} (hk : ∀ u, dist (f (P.foot u)) (Q.foot u) ≤ K)
    {x : P.X} {v w : S} (hv : P.foot v = x) (hw : P.foot w = x) (n : ℕ) :
    Q.kernel (f x) (f (P.ray v n)) (f (P.ray w n)) ≤ Q.visual (f x) v w + 6*stepError n := by
  have hv' := hk v
  have hw' := hk w
  rw [hv] at hv'
  rw [hw] at hw'
  have ht := ((decay (2*K)).const_mul 2).const_add (Q.visual (f x) v w)
  rw [mul_zero, add_zero] at ht
  rw [← sub_le_iff_le_add]
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  apply (h.monotone_adjusted he h0 hs hv hw hm).trans
  apply (sub_le_self _ (mul_nonneg (by norm_num) (exp_nonneg _))).trans
  exact Q.boundary_lower hs hv' hw' (n := m) (hk (A.flow m v)) (hk (A.flow m w))

end Quasi

end Cover
end MarkedFibres
