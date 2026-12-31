-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ManifoldLink
public import MarkedFibres.Lifting
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The neighbourhood and finiteness deductions for marked manifolds

A marking is given by a choice of basepoint and a representative of the
group isomorphism. An equivalence is witnessed by a surjective equivariant
isometry of universal covers. The same manifold may appear many times.
-/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory ContactRigidity

namespace MarkedFibres.Marked

variable {Γ : Type} [Group Γ] {d : ℕ} (P Q : Marked Γ d)

@[reducible] def baseMetric : MetricSpace P.M := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := P.M) (𝓡 (d + 1))
  exact TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) P.M

def diameter : ℝ :=
  letI := P.baseMetric
  Metric.diam (univ : Set P.M)

theorem diameter_nonneg : 0 ≤ P.diameter := by
  let metricP := P.baseMetric
  exact Metric.diam_nonneg

/-- Lifting a minimizing segment in the quotient, with a choice of
translate for the second endpoint. -/
def LiftsDistances : Prop :=
  letI := P.metric
  letI := P.baseMetric
  ∀ x y : P.Lift, ∃ g, dist x (P.deck g y) ≤ dist x.proj y.proj

/-- The two distance inequalities are on the actual universal covers. -/
def Near (ε : ℝ) : Prop :=
  letI := P.metric
  letI := Q.metric
  ∃ f : P.Lift → Q.Lift, (∀ g x, f (P.deck g x) = Q.deck g (f x)) ∧
    ∀ x y, (1+ε)⁻¹ * dist x y - ε ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ (1+ε)*dist x y + ε

theorem equivalence_refl : P.Equivalent P :=
  ⟨id, fun _ _ => rfl, Function.surjective_id, fun _ _ => rfl⟩

theorem equivalence_symm (h : P.Equivalent Q) : Q.Equivalent P := by
  let mP := P.metric
  let mQ := Q.metric
  obtain ⟨f, hi, hs, he⟩ := h
  let e : P.Lift ≃ᵢ Q.Lift := ⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩
  have he' (g : Γ) (x : P.Lift) : e (P.deck g x) = Q.deck g (e x) := he g x
  refine ⟨e.symm, e.symm.isometry, e.symm.surjective, ?_⟩
  intro g y
  apply e.injective
  rw [e.apply_symm_apply, he', e.apply_symm_apply]

theorem equivalence_trans {R : Marked Γ d} (h : P.Equivalent Q) (k : Q.Equivalent R) :
    P.Equivalent R := by
  let mP := P.metric
  let mQ := Q.metric
  let mR := R.metric
  obtain ⟨f, hi, hs, he⟩ := h
  obtain ⟨g, gi, gs, ge⟩ := k
  refine ⟨g ∘ f, gi.comp hi, gs.comp hs, ?_⟩
  intro a x
  simp only [Function.comp_apply, he a x, ge a (f x)]

/-- The family includes every closed marked realization of the given lengths. -/
abbrev Family (d : ℕ) (ℓ : Γ → ℝ) := {P : Marked Γ d // P.Realizes ℓ}

abbrev Restricted (d : ℕ) (ℓ : Γ → ℝ) (κ : ℝ) := {P : Family d ℓ // P.val.Pinched κ}

def markedSetoid (d : ℕ) (ℓ : Γ → ℝ) (κ : ℝ) : Setoid (Restricted d ℓ κ) where
  r i j := i.val.val.Equivalent j.val.val
  iseqv := ⟨fun i => i.val.val.equivalence_refl,
    fun {i j} => i.val.val.equivalence_symm j.val.val,
    fun {i j _} => i.val.val.equivalence_trans j.val.val⟩

abbrev MarkedClasses (d : ℕ) (ℓ : Γ → ℝ) (κ : ℝ) := Quotient (markedSetoid d ℓ κ)

/-- Background facts for negative curvature and the chosen normalization.
The aligned maps have the same time and preserve the deck action. -/
structure FamilyData (d : ℕ) (ℓ : Γ → ℝ) where
  lines : ∀ P : Family d ℓ, P.val.Lines
  align : ∀ W P : Family d ℓ, P.val.Alignment (lines P) (W.val.motion (lines W))
  lift : ∀ P : Family d ℓ, P.val.LiftsDistances

namespace FamilyData

variable {ℓ : Γ → ℝ} (F : FamilyData d ℓ) (hd : 1 ≤ d)

def view (W P : Family d ℓ) : Cover (W.val.motion (F.lines W)) :=
  P.val.asCover hd (F.lines P) (F.align W P)

theorem reps (W P : Family d ℓ) (x : P.val.Lift) {D : ℝ} (hD : P.val.diameter ≤ D) :
    (F.view hd W P).Representatives x D := by
  let mP := P.val.baseMetric
  intro y
  obtain ⟨g, hg⟩ := F.lift P x y
  have hdiam : dist x.proj (UniversalCover.proj (x₀ := P.val.base) y) ≤ P.val.diameter :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  exact ⟨g, hg.trans (hdiam.trans hD)⟩

/-- The threshold produced by the paper's uniform angular theorem.
This statement is kept separate from every background result. -/
def Small (κ δ : ℝ) : Prop :=
  ∀ W P Q : Family d ℓ, Q.val.Pinched κ →
    (F.view hd W P).Criterion (F.view hd W Q) δ

/-- The target-only comparison assumptions. -/
def Bounds (κ H : ℝ) : Prop :=
  ∀ W P Q : Family d ℓ, Q.val.Pinched κ →
    (F.view hd W P).Comparison (F.view hd W Q) H

/-- Standard volume comparisons for pinched simply connected covers. -/
def Volumes (κ : ℝ) (lo hi : ℝ → ℝ) :=
  ∀ W : Family d ℓ, ∀ P : Restricted d ℓ κ, (F.view hd W P.val).VolumeBounds lo hi

end FamilyData

open FamilyData

/-- Main Theorem `main:finite` / Theorem `finitecodes` (quasi-isometry clause):
for `d ≥ 3` (`dim = d + 1 ≥ 4`) and `δ > 0`, there is a uniform `ε > 0` independent of `G`, `ℓ`,
and any source lower curvature bound such that whenever `Q` is pinched in `[-κ, -1]`,
`F : FamilyData d ℓ` supplies `Lines`, `Alignment`, and `LiftsDistances`, `F.Bounds` holds with
fibre bound `arcosh 2`, and `F.Small` (the paper's Theorem `unif`) holds at scale `δ`,
then `P.Near Q ε` implies `P.Equivalent Q`. -/
theorem neighbourhood {κ δ : ℝ} (hd : 3 ≤ d) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Type} [Group G] (ℓ : G → ℝ) (F : FamilyData d ℓ)
      (P Q : Family d ℓ), Q.val.Pinched κ →
      F.Bounds (by omega) κ (Real.arcosh 2) → F.Small (by omega) κ δ →
      P.val.Near Q.val ε → P.val.Equivalent Q.val := by
  have hd' : 1 ≤ d := by omega
  obtain ⟨ε, he, hb⟩ := Cover.neighbourhood hδ
  refine ⟨ε, he, ?_⟩
  intro G _ ℓ F P Q hq hc hs hnear
  obtain ⟨f, hf, hm⟩ := hnear
  let o := (UniversalCover.basepointLift P.val.base).val
  have hrep := F.reps hd' P P o le_rfl
  exact hb (F.view hd' P P) (F.view hd' P Q) (hc P P Q hq)
    ⟨o, _, hrep⟩ (hs P P Q hq) f hf (.inl hm)

/-- Main Theorem `main:finite` / Theorem `finitecodes` (uniform cardinality bound):
for `d ≥ 3`, `δ > 0`, `D ≥ 0`, and positive lower volume function `lo`, there is `b : ℕ`
independent of `G` and `ℓ` such that whenever `F : FamilyData d ℓ` supplies `Lines`, `Alignment`,
and `LiftsDistances`, `F.Bounds` (at `arcosh 2`), `F.Small` (Theorem `unif` at `δ`), and
`F.Volumes` (`lo`, `hi`) hold, and at least one pinched realization has diameter `≤ D`,
then `MarkedClasses d ℓ κ` is finite with cardinality `≤ b`. -/
theorem bounded_count {κ δ D : ℝ} (hd : 3 ≤ d) (hδ : 0 < δ) (hD : 0 ≤ D)
    (lo hi : ℝ → ℝ) (hl : ∀ t, 0 < t → 0 < lo t) :
    ∃ b : ℕ, ∀ {G : Type} [Group G] (ℓ : G → ℝ) (F : FamilyData d ℓ),
      F.Bounds (by omega) κ (Real.arcosh 2) → F.Small (by omega) κ δ →
      F.Volumes (by omega) κ lo hi →
      (∃ W : Restricted d ℓ κ, W.val.val.diameter ≤ D) →
      Finite (MarkedClasses d ℓ κ) ∧ Nat.card (MarkedClasses d ℓ κ) ≤ b := by
  have hd' : 1 ≤ d := by omega
  have hH := Real.arcosh_nonneg (by norm_num : (1:ℝ) ≤ 2)
  obtain ⟨b, hb⟩ := Cover.finiteness lo hi hl hD hH hδ
  refine ⟨b, ?_⟩
  intro G _ ℓ F hc hs vol h
  obtain ⟨W, hw⟩ := h
  let X := fun i : Restricted d ℓ κ => F.view hd' W.val i.val
  let o := (UniversalCover.basepointLift W.val.val.base).val
  obtain ⟨z, hz⟩ := (X W).onto o
  have hr : (X W).Representatives ((X W).foot z) D := by
    rw [hz]
    exact F.reps hd' W.val W.val o hw
  exact hb z (X W) X hr (vol _ W) (vol W.val)
    (fun i => (hc _ W.val i.val i.property).diameter)
    (fun i => (hc _ i.val W.val W.property).diameter)
    (fun i j _ => hc _ i.val j.val j.property)
    (fun i j _ => hs _ i.val j.val j.property)

/-- Main Theorem `main:finite` (finiteness without a supplied diameter bound):
for `d ≥ 3`, `δ > 0`, positive `lo`, `ℓ : Γ → ℝ`, and `F : FamilyData d ℓ` (`Lines`, `Alignment`,
`LiftsDistances`) satisfying `F.Bounds` (at `arcosh 2`), `F.Small` (Theorem `unif` at `δ`),
and `F.Volumes` (`lo`, `hi`), `MarkedClasses d ℓ κ` is finite (including the empty family). -/
theorem finite {κ δ : ℝ} (hd : 3 ≤ d) (hδ : 0 < δ) (lo hi : ℝ → ℝ)
    (hl : ∀ t, 0 < t → 0 < lo t) (ℓ : Γ → ℝ) (F : FamilyData d ℓ)
    (hc : F.Bounds (by omega) κ (Real.arcosh 2)) (hs : F.Small (by omega) κ δ)
    (vol : F.Volumes (by omega) κ lo hi) : Finite (MarkedClasses d ℓ κ) := by
  classical
  by_cases h : Nonempty (Restricted d ℓ κ)
  · let W := Classical.choice h
    obtain ⟨b, hb⟩ := bounded_count (κ := κ) hd hδ W.val.val.diameter_nonneg lo hi hl
    exact (hb ℓ F hc hs vol ⟨W, le_rfl⟩).1
  have empty := not_nonempty_iff.mp h
  exact Finite.of_surjective (Quotient.mk (markedSetoid d ℓ κ)) Quotient.mk_surjective

theorem projection_le (x y : P.Lift) :
    letI := P.metric
    letI := P.baseMetric
    dist x.proj y.proj ≤ dist x y := by
  let m := P.metric
  let mb := P.baseMetric
  have h := (UniversalCover.isLocalRiemannianIsometry_proj
    (I := 𝓡 (d+1)) P.base).riemannianEDist_le x y
  rw [← IsRiemannianManifold.out (I := 𝓡 (d+1)), ← IsRiemannianManifold.out (I := 𝓡 (d+1)),
    edist_dist, edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h

/-- A minimizing translate close to x is forced to lie in the same sheet. -/
theorem near_projection (h : P.LiftsDistances) (x : P.Lift) :
    letI := P.metric
    letI := P.baseMetric
    ∀ᶠ y in 𝓝 x, dist x y = dist x.proj y.proj := by
  let m := P.metric
  let mb := P.baseMetric
  obtain ⟨U, hu, hx, hi⟩ := (UniversalCover.isCoveringMap P.base).isLocalHomeomorph.isLocallyInjective x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu x hx
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  obtain ⟨g, hg⟩ := h x y
  have hl := P.projection_le x y
  have hb : P.deck g y ∈ Metric.ball x r :=
    Metric.mem_ball'.mpr ((hg.trans hl).trans_lt (Metric.mem_ball'.mp hy))
  have he : P.deck g y = y := hi (hsub hb) (hsub hy) (UniversalCover.proj_smul _ _)
  rw [he] at hg
  exact le_antisymm hg hl

/-- The marking is represented by an equivariant homeomorphic lift,
without any quantitative hypothesis on that lift. -/
def BilipschitzMarking (K : ℝ) : Prop :=
  letI := P.baseMetric
  letI := Q.baseMetric
  ∃ f : P.M ≃ₜ Q.M, (∀ x y, dist (f x) (f y) ≤ K * dist x y) ∧
    (∀ x y, dist (f.symm x) (f.symm y) ≤ K * dist x y) ∧
    ∃ F : P.Lift ≃ₜ Q.Lift,
      (∀ x, (F x).proj = f x.proj) ∧ (∀ g x, F (P.deck g x) = Q.deck g (F x))

theorem lift_lipschitz {U : Type} [TopologicalSpace U] {T : Motion Γ U}
    (hd : 1 ≤ d) (L : P.Lines) (E : P.Alignment L T) (hQ : Q.LiftsDistances)
    (K : ℝ) (hk : 0 ≤ K) (f : P.M → Q.M) (F : P.Lift → Q.Lift) (hF : Continuous F)
    (hpr : ∀ x, (F x).proj = f x.proj)
    (hl : letI := P.baseMetric; letI := Q.baseMetric
           ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    letI := P.metric
    letI := Q.metric
    ∀ x y, dist (F x) (F y) ≤ K * dist x y := by
  let mP := P.metric
  let mQ := Q.metric
  let mbP := P.baseMetric
  let mbQ := Q.baseMetric
  refine (P.asCover hd L E).local_to_global (f := F) hF
    (show ∀ x : P.Lift, ∀ᶠ y in 𝓝 x, dist (F x) (F y) ≤ K * dist x y from ?_)
  intro x
  filter_upwards [hF.continuousAt (x := x) (Q.near_projection hQ (F x))] with y hy
  change dist (F x) (F y) = dist (F x).proj (F y).proj at hy
  rw [hy, hpr, hpr]
  exact (hl _ _).trans (mul_le_mul_of_nonneg_left (P.projection_le x y) hk)

theorem bilipschitz_near {ℓ : Γ → ℝ} (F : FamilyData d ℓ) (hd : 1 ≤ d)
    (X Y : Family d ℓ) {ε : ℝ} (he : 0 < ε)
    (h : X.val.BilipschitzMarking Y.val (1+ε)) : X.val.Near Y.val ε := by
  let mX := X.val.metric
  let mY := Y.val.metric
  obtain ⟨f,hf,hg,e,hpr,heq⟩ := h
  have hk : 0 < 1+ε := by positivity
  have hg' (y : Y.val.Lift) : (e.symm y).proj = f.symm y.proj := by
    apply f.injective
    rw [← hpr, e.apply_symm_apply, f.apply_symm_apply]
  have up := X.val.lift_lipschitz Y.val hd _ (F.align X X) (F.lift Y) (1+ε) hk.le
    f e e.continuous hpr hf
  have down := Y.val.lift_lipschitz X.val hd _ (F.align X Y) (F.lift X) (1+ε) hk.le
    f.symm e.symm e.symm.continuous hg' hg
  refine ⟨e, heq, fun x y => ⟨?_, (up x y).trans (le_add_of_nonneg_right he.le)⟩⟩
  have hxy := down (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply] at hxy
  exact (sub_le_self _ he.le).trans ((inv_mul_le_iff₀ hk).mpr hxy)

/-- Main Theorem `main:finite` / Theorem `finitecodes` (combined quasi-isometry and bilipschitz
rigidity neighbourhood): for `d ≥ 3` and `δ > 0`, there is a uniform `ε > 0` independent of `G`,
`ℓ`, and any source lower curvature bound such that whenever `Y` is pinched in `[-κ, -1]`,
`F : FamilyData d ℓ` supplies `Lines`, `Alignment`, and `LiftsDistances`, `F.Bounds` holds at
`arcosh 2`, and `F.Small` (Theorem `unif`) holds at `δ`, either `X.Near Y ε` or
`X.BilipschitzMarking Y (1 + ε)` implies `X.Equivalent Y`. -/
theorem neighbourhood_both {κ δ : ℝ} (hd : 3 ≤ d) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Type} [Group G] (ℓ : G → ℝ) (F : FamilyData d ℓ)
      (X Y : Family d ℓ), Y.val.Pinched κ →
      F.Bounds (by omega) κ (Real.arcosh 2) → F.Small (by omega) κ δ →
      (X.val.Near Y.val ε ∨ X.val.BilipschitzMarking Y.val (1+ε)) → X.val.Equivalent Y.val := by
  obtain ⟨ε, he, hb⟩ := neighbourhood (κ := κ) hd hδ
  refine ⟨ε, he, ?_⟩
  intro G _ ℓ F X Y hy hc hs h
  exact hb ℓ F X Y hy hc hs (h.elim id (bilipschitz_near F (by omega) X Y he))

end MarkedFibres.Marked
