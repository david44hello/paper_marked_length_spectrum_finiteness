-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Boundary
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # The three-ray test, including continuity at ideal endpoints -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)

/-- Background results for a pair of aligned covers. H is the projected
diameter bound in [WPI, (6)]. No small-fibre rigidity is included here. -/
structure Comparison (H : ℝ) : Prop where
  matched : P.Matched Q
  strong : Q.Strong
  midpoint : Q.Midpoint
  diameter : P.Fibres Q H
  rays : ∀ n : ℕ, Continuous (fun v => Q.ray v n)
  flip : Continuous A.flip

theorem four (h : P.Strong) (o a b c d : P.X) :
    P.kernel o a b ≤ P.kernel o a c + P.kernel o c d + P.kernel o b d := by
  have ht := h o c d b
  rw [P.comm o d b] at ht
  linarith [h o a c b]

/-- If o and a are within K of the initial point and the time-n point on
one line, the kernel from a to any later ray point is exponentially small. -/
theorem ray_tail {o a : P.X} {v : S} {K : ℝ} {n m : ℕ} (hn : n ≤ m)
    (ho : dist o (P.foot v) ≤ K) (ha : dist a (P.ray v n) ≤ K) :
    P.kernel o a (P.ray v m) ≤ exp (2*K - n) := by
  have h1 := dist_triangle4 (P.foot v) o a (P.ray v n)
  have h2 := dist_triangle (P.foot v) o (P.ray v m)
  have h3 := dist_triangle a (P.ray v n) (P.ray v m)
  rw [P.dist_ray, dist_comm _ o] at h1 h2
  rw [P.dist_ray_le v hn] at h3
  rw [kernel, exp_le_exp, gromovProduct_eq]
  linarith

theorem boundary_lower (h : P.Strong) {o a b : P.X} {v w : S} {K : ℝ} {n : ℕ}
    (hv : dist o (P.foot v) ≤ K) (hw : dist o (P.foot w) ≤ K)
    (ha : dist a (P.ray v n) ≤ K) (hb : dist b (P.ray w n) ≤ K) :
    P.kernel o a b ≤ P.visual o v w + 2 * exp (2*K - n) := by
  apply ge_of_tendsto ((P.kernel_limit o v w).add_const _)
  filter_upwards [eventually_ge_atTop n] with m hm
  linarith [P.four h o a b (P.ray v m) (P.ray w m),
    P.ray_tail hm hv ha, P.ray_tail hm hw hb]

theorem ray_error (h : P.Strong) {o : P.X} {v w : S} {K : ℝ}
    (hv : dist o (P.foot v) ≤ K) (hw : dist o (P.foot w) ≤ K) (n : ℕ) :
    dist (P.visual o v w) (P.kernel o (P.ray v n) (P.ray w n)) ≤ 2 * exp (2*K - n) := by
  have hK : 0 ≤ K := dist_nonneg.trans hv
  have ha : dist (P.ray v n) (P.ray v n) ≤ K := (dist_self _).le.trans hK
  have hb : dist (P.ray w n) (P.ray w n) ≤ K := (dist_self _).le.trans hK
  rw [Real.dist_eq, abs_le]
  refine ⟨by linarith [P.boundary_lower h hv hw ha hb], sub_le_iff_le_add.mpr ?_⟩
  apply le_of_tendsto (P.kernel_limit o v w)
  filter_upwards [eventually_ge_atTop n] with m hm
  have ht := P.four h o (P.ray v m) (P.ray w m) (P.ray v n) (P.ray w n)
  rw [P.comm o (P.ray v m) (P.ray v n), P.comm o (P.ray w m) (P.ray w n)] at ht
  linarith [P.ray_tail hm hv ha, P.ray_tail hm hw hb]

variable {P Q} {H : ℝ}
namespace Comparison

theorem visual_cont (h : P.Comparison Q H) (o : Q.X) (v : S) :
    ContinuousOn (Q.visual o v) {w | P.foot w = P.foot v} := by
  let K := dist o (Q.foot v) + H
  have hb (w : S) (hw : P.foot w = P.foot v) : dist o (Q.foot w) ≤ K :=
    (dist_triangle _ (Q.foot v) _).trans (add_le_add_right (h.diameter _ _ hw.symm) _)
  have hu : TendstoUniformlyOn (fun n w => Q.kernel o (Q.ray v n) (Q.ray w n))
      (Q.visual o v) atTop {w | P.foot w = P.foot v} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := (decay (2*K)).const_mul 2
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn w hw
    exact (Q.ray_error h.strong (hb v rfl) (hb w hw) n).trans_lt hn
  apply hu.continuousOn
  apply Eventually.frequently
  filter_upwards with n
  have hc := h.rays n
  simp only [kernel, gromovProduct_eq]
  exact (Continuous.rexp (Continuous.neg (Continuous.div_const
    ((continuous_const.add (continuous_const.dist hc)).sub (continuous_const.dist hc)) _))).continuousOn

theorem balanced (h : P.Comparison Q H) (o : Q.X) (v : S) :
    ∃ w, P.foot w = P.foot v ∧ Q.visual o v w = Q.visual o v (A.flip w) := by
  let F := {w | P.foot w = P.foot v}
  have hv : v ∈ F := rfl
  have hr : A.flip v ∈ F := P.flip_foot v
  have hf := h.visual_cont o v
  have hg : ContinuousOn (fun w => Q.visual o v (A.flip w)) F :=
    hf.comp h.flip.continuousOn (fun w (hw : P.foot w = P.foot v) =>
      (P.flip_foot w).trans hw)
  rcases le_total (Q.visual o v v) (Q.visual o v (A.flip v)) with hle | hle
  · exact (P.connected _).intermediate_value₂ hv hr hf hg hle (by simpa [A.invol v] using hle)
  · exact (P.connected _).intermediate_value₂ hr hv hf hg (by simpa [A.invol v] using hle) hle

end Comparison

/-- Only the one-sided estimate from the metric approximation is needed. -/
def ErrorAt (P Q : Cover A) (x : P.X) (o : Q.X) (β : ℝ) : Prop :=
  ∀ v w, P.foot v = x → P.foot w = x → P.separation v w ≤ Q.visual o v w + β

variable {x : P.X} {o : Q.X} {β : ℝ}

theorem ErrorAt.shift_sum (h : P.ErrorAt Q x o β) (hm : P.Matched Q)
    {v w : S} (hv : P.foot v = x) (hw : P.foot w = x)
    (hl : 1/3 ≤ Q.visual o v w) :
    Q.shift o v + Q.shift o w ≤ 6*β := by
  have hb := h v w hv hw
  rw [P.two_base Q hm o v w (hv.trans hw.symm)] at hb
  have hk : 0 < Q.visual o v w := by linarith
  have he := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp ((Q.shift o v + Q.shift o w)/2)) hk.le
  by_contra! hn
  have hn' : 0 ≤ β := by
    have hs := h v (A.flip v) hv ((P.flip_foot _).trans hv)
    rw [P.sep_opposite] at hs
    linarith [Q.visual_le_one o v (A.flip v)]
  nlinarith only [hb, he, mul_le_mul_of_nonneg_right hl
    (show 0 ≤ Q.shift o v + Q.shift o w by linarith), hn]

theorem ErrorAt.shift_bound (h : P.ErrorAt Q x o β) (hc : P.Comparison Q H)
    (hb : β ≤ 1/3) {v : S} (hv : P.foot v = x) : Q.shift o v ≤ 6*β := by
  obtain ⟨w, hw, he⟩ := hc.balanced o v
  have hw' := hw.trans hv
  have hr := (P.flip_foot w).trans hw'
  have ht := Q.visual_triangle hc.strong o w v (A.flip w)
  rw [Q.visual_comm o w v, ← he] at ht
  have ha := h w _ hw' hr
  rw [P.sep_opposite] at ha
  have hl : 1/3 ≤ Q.visual o v w := by linarith
  linarith [h.shift_sum hc.matched hv hw' hl, h.shift_sum hc.matched hv hr (he ▸ hl),
    Q.shifts_nonneg o w]

def tolerance (δ : ℝ) := min (1/3) (log (cosh (δ/2))/6)

theorem tolerance_pos {δ : ℝ} (hd : 0 < δ) : 0 < tolerance δ :=
  lt_min (by norm_num) (div_pos (log_pos (one_lt_cosh.mpr (by positivity))) (by norm_num))

theorem ErrorAt.radius (h : P.ErrorAt Q x o β) (hc : P.Comparison Q H)
    {δ : ℝ} (hd : 0 < δ) (hb : β ≤ tolerance δ)
    {v : S} (hv : P.foot v = x) : dist o (Q.foot v) ≤ δ / 2 := by
  obtain ⟨hsmall, hlog⟩ := le_min_iff.mp hb
  have hu (w : S) (hw : P.foot w = x) : exp (Q.shift o w) ≤ cosh (δ/2) := by
    have he : Q.shift o w ≤ log (cosh (δ/2)) := by linarith [h.shift_bound hc hsmall hw]
    exact (exp_le_exp.mpr he).trans_eq (exp_log (cosh_pos _))
  have hcosh : cosh (dist o (Q.foot v)) ≤ cosh (δ/2) := by
    linarith [Q.pole hc.midpoint o v, hu v hv, hu (A.flip v) ((P.flip_foot _).trans hv)]
  simpa [abs_of_nonneg (half_pos hd).le] using cosh_le_cosh.mp hcosh

theorem ErrorAt.diameter (h : P.ErrorAt Q x o β) (hc : P.Comparison Q H)
    {δ : ℝ} (hd : 0 < δ) (hb : β ≤ tolerance δ) (v w : S)
    (hv : P.foot v = x) (hw : P.foot w = x) : dist (Q.foot v) (Q.foot w) ≤ δ := by
  linarith [dist_triangle_left (Q.foot v) (Q.foot w) o,
    h.radius hc hd hb hv, h.radius hc hd hb hw]

end Cover
end MarkedFibres
