-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ContactRigidity.Marked.FreeFlow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import MarkedFibres.Finiteness

/-!
# Marked closed manifolds and their lifted geodesics

Uses ContactRigidity's definitions on the unit cosphere bundle. The
argument for fibre connectedness specializes its dual sphere argument
to the (generally noncompact) universal cover.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory ContactRigidity

noncomputable section
namespace MarkedFibres

variable (Γ : Type) [Group Γ] (d : ℕ)

/-- Choose one representative of the marking. -/
structure Marked where
  M : ClosedManifold.{0} d
  base : M
  negative : M.NegativelyCurved
  marking : Γ ≃* FundamentalGroup M base

namespace Marked
variable {Γ d} (P Q : Marked Γ d)

/-- Marked lengths, with multiplicities as periods including iterates. -/
def Realizes (ℓ : Γ → ℝ) : Prop :=
  ∀ γ, γ ≠ 1 → ∀ t, HasGeodesicLength P.M P.base (P.marking γ) t ↔ t = ℓ γ

theorem same_lengths {ℓ : Γ → ℝ} (hp : P.Realizes ℓ) (hq : Q.Realizes ℓ) :
    EqualMarkedLengths P.M Q.M P.base Q.base (P.marking.symm.trans Q.marking) := by
  intro γ hn t t' h h'
  obtain ⟨g, rfl⟩ := P.marking.surjective γ
  have hg : g ≠ 1 := fun e => hn (by rw [e, map_one])
  have ht := (hp g hg t).mp h
  have ht' := (hq g hg t').mp (by simpa using h')
  exact ht'.trans ht.symm

/-- Target pinching in terms of the actual Levi-Civita connection. -/
def Pinched (κ : ℝ) : Prop :=
  ∀ (x : P.M) (v w : TangentSpace (𝓡 (d + 1)) x), LinearIndependent ℝ ![v,w] →
    (CovariantDerivative.leviCivitaConnection (𝓡 (d+1)) P.M).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (d+1))) x v w ∈ Icc (-κ) (-1)

abbrev Lift := UniversalCover P.base

abbrev Unit := UnitBundle d P.Lift

@[reducible] def metric : MetricSpace P.Lift := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := P.Lift) (𝓡 (d + 1))
  exact TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) P.Lift

def deck (g : Γ) (x : P.Lift) : P.Lift := P.marking g • x

def flow (t : ℝ) (v : P.Unit) : P.Unit := geodesicFlow d _ t v

theorem deck_isometry (g : Γ) : letI := P.metric; Isometry (P.deck g) := by
  let metricP := P.metric
  intro x y
  change Manifold.riemannianEDist (𝓡 (d+1)) (P.marking g • x) (P.marking g • y) =
    Manifold.riemannianEDist (𝓡 (d+1)) x y
  apply le_antisymm ((isLocalRiemannianIsometry_smul (P.marking g)).riemannianEDist_le x y)
  simpa only [inv_smul_smul] using
    (isLocalRiemannianIsometry_smul (P.marking g)⁻¹).riemannianEDist_le
      (P.marking g • x) (P.marking g • y)

theorem line (v : P.Unit) (s t : ℝ) :
    letI := P.metric
    dist (P.flow s v).foot (P.flow t v).foot = |s - t| := by
  let metricP := P.metric
  have h := riemannianEDist_foot_flow P.negative P.base v s t
  rw [← IsRiemannianManifold.out (I := 𝓡 (d+1)), edist_dist] at h
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)).mp h

theorem sphere_connected (hd : 1 ≤ d) (x : P.Lift) :
    IsConnected {v : P.Unit | v.foot = x} := by
  let V := TangentSpace (𝓡 (d+1)) x
  have hr : 1 < finrank ℝ V := by
    have h : finrank ℝ V = d + 1 := finrank_euclideanSpace_fin
    omega
  have h1 := isConnected_dual_sphere (V := V) hr
  let S := {p : V →L[ℝ] ℝ | ‖p‖ = 1}
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp h1
  let embed : S → P.Unit :=
    fun p => ⟨TotalSpace.mk' (Model (d+1) →L[ℝ] ℝ) x p.val, p.property⟩
  have hc : Continuous embed := by
    refine continuous_induced_rng.mpr ?_
    exact (FiberBundle.continuous_totalSpaceMk (Model (d+1) →L[ℝ] ℝ)
      (fun y : P.Lift => TangentSpace (𝓡 (d+1)) y →L[ℝ] ℝ) x).comp continuous_subtypeVal
  have hs : range embed = {v : P.Unit | v.foot = x} := by
    apply Subset.antisymm
    · rintro _ ⟨q, rfl⟩
      exact (rfl : (embed q).foot = x)
    · rintro ⟨⟨y,p⟩,hp⟩ h
      obtain rfl : y = x := h
      exact ⟨⟨p,hp⟩,rfl⟩
  rw [← hs]
  exact isConnected_range hc

/-- Covering-space version of marked isometry. -/
def Equivalent : Prop :=
  letI := P.metric
  letI := Q.metric
  ∃ f : P.Lift → Q.Lift, Isometry f ∧ Function.Surjective f ∧
    ∀ g x, f (P.deck g x) = Q.deck g (f x)

/-- The standard geodesic joining and reversal facts, stated before
any comparison of two covers. -/
structure Lines where
  flip : P.Unit → P.Unit
  invol : Function.Involutive flip
  continuous : Continuous flip
  reversed : ∀ t v, (P.flow t (flip v)).foot = (P.flow (-t) v).foot
  join : ∀ x y : P.Lift, ∃ v : P.Unit, ∃ t, v.foot = x ∧ (P.flow t v).foot = y

def motion (L : P.Lines) : Motion Γ P.Unit where
  flow := P.flow
  zero := geodesicFlow_zero P.base
  flip := L.flip
  invol := L.invol
  deck := fun g => unitDeck (P.marking g)

variable {U : Type} [TopologicalSpace U] {T : Motion Γ U}

/-- Normalized, marked, time-preserving conjugacy from the common flow. -/
structure Alignment (L : P.Lines) (T : Motion Γ U) where
  H : U ≃ₜ P.Unit
  time : ∀ t u, H (T.flow t u) = P.flow t (H u)
  reverse : ∀ u, H (T.flip u) = L.flip (H u)
  equivariant : ∀ g u, H (T.deck g u) = unitDeck (P.marking g) (H u)

def asCover (hd : 1 ≤ d) (L : P.Lines) (E : P.Alignment L T) : Cover T where
  X := P.Lift
  metric := P.metric
  foot := fun v => (E.H v).foot
  deck := P.deck
  equivariant g v := by rw [E.equivariant]; exact foot_unitDeck _ _
  isom := P.deck_isometry
  connected x := by
    have he : {v : U | (E.H v).foot = x} = E.H.symm '' {w : P.Unit | w.foot = x} := by
      ext v
      change (E.H v).foot = x ↔ ∃ w, w.foot = x ∧ E.H.symm w = v
      exact ⟨fun h => ⟨E.H v, h, E.H.symm_apply_apply v⟩,
        by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
    rw [he]
    exact ((P.sphere_connected hd x).image E.H.symm E.H.symm.continuous.continuousOn).isPreconnected
  reverse t v := by rw [E.time, E.time, E.reverse, L.reversed]
  line v s t := by rw [E.time, E.time]; exact P.line _ _ _
  join x y := by
    obtain ⟨v, t, hv, ht⟩ := L.join x y
    exact ⟨E.H.symm v, t, by simpa using hv, by rw [E.time, E.H.apply_symm_apply, ht]⟩

end Marked
end MarkedFibres
