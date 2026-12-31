-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.Packing

/-! # Counting the quotient by marked isometry -/

@[expose] public section

open Filter Real Metric
open scoped Topology

noncomputable section
namespace MarkedFibres
namespace Cover

variable {Γ S : Type} [TopologicalSpace S] {A : Motion Γ S} (P Q : Cover A)


theorem marked_refl : P.MarkedIsometric P :=
  ⟨id, fun _ _ => rfl, Function.surjective_id, fun _ _ => rfl⟩

theorem marked_symm (h : P.MarkedIsometric Q) : Q.MarkedIsometric P := by
  obtain ⟨f, hi, hs, he⟩ := h
  let e : P.X ≃ᵢ Q.X := ⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩
  have he' (g : Γ) (x : P.X) : e (P.deck g x) = Q.deck g (e x) := he g x
  refine ⟨e.symm, e.symm.isometry, e.symm.surjective, ?_⟩
  intro g y
  apply e.injective
  rw [e.apply_symm_apply, he', e.apply_symm_apply]

theorem marked_trans (R : Cover A) (h : P.MarkedIsometric Q) (k : Q.MarkedIsometric R) :
    P.MarkedIsometric R := by
  obtain ⟨f, hi, hs, he⟩ := h
  obtain ⟨g, gi, gs, ge⟩ := k
  refine ⟨g ∘ f, gi.comp hi, gs.comp hs, ?_⟩
  intro a x
  simp only [Function.comp_apply, he a x, ge a (f x)]

def markingSetoid {I : Type*} (X : I → Cover A) : Setoid I where
  r i j := (X i).MarkedIsometric (X j)
  iseqv := ⟨fun i => (X i).marked_refl, fun {i j} => (X i).marked_symm (X j),
    fun {i j k} => (X i).marked_trans (X j) (X k)⟩

abbrev Classes {I : Type*} (X : I → Cover A) := Quotient (markingSetoid X)

/-- Uniform bound for the marked isometry classes. Only the reference cover W
has a prescribed quotient diameter bound. The comparison-volume functions,
large-fibre bound H and the threshold δ are fixed uniformly. -/
theorem finiteness (lo hi : ℝ → ℝ) (hl : ∀ t, 0 < t → 0 < lo t)
    {D H δ : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (hd : 0 < δ) :
    ∃ b : ℕ, ∀ {G U : Type} {I : Type*} [TopologicalSpace U] {T : Motion G U}
      (z : U) (W : Cover T) (X : I → Cover T),
      W.Representatives (W.foot z) D → W.VolumeBounds lo hi →
      (∀ i, (X i).VolumeBounds lo hi) →
      (∀ i, W.Fibres (X i) H) → (∀ i, (X i).Fibres W H) →
      (∀ i j, i ≠ j → (X i).Comparison (X j) H) →
      (∀ i j, i ≠ j → (X i).Criterion (X j) δ) →
      Finite (Classes X) ∧ Nat.card (Classes X) ≤ b := by
  obtain ⟨b, hb⟩ := count (packingSize lo hi) hD hH hd
  refine ⟨b, ?_⟩
  intro G U I _ T z W X hr V V' hout hin hc hk
  let repr : Classes X → I := Quotient.out
  have hinj : Function.Injective repr := by
    intro i j h
    exact (Quotient.out_eq i).symm.trans
      ((congrArg (Quotient.mk (markingSetoid X)) h).trans (Quotient.out_eq j))
  apply hb z W (fun i : Classes X => X (repr i)) hr (V.nets hl z)
    (fun i => (V' (repr i)).nets hl z) (fun i => hout _) (fun i => hin _)
    (fun i j h => hc _ _ (hinj.ne h)) (fun i j h => hk _ _ (hinj.ne h))
  intro i j he
  have h : Quotient.mk (markingSetoid X) (repr i) =
      Quotient.mk (markingSetoid X) (repr j) := Quotient.sound he
  exact (Quotient.out_eq i).symm.trans (h.trans (Quotient.out_eq j))

/-- No common diameter bound is needed for qualitative finiteness. If
the family is nonempty, choose a single compact quotient in it. -/
theorem finite_classes {I : Type*} (X : I → Cover A) {lo hi : ℝ → ℝ}
    (hl : ∀ t, 0 < t → 0 < lo t) {H δ : ℝ} (hH : 0 ≤ H) (hd : 0 < δ)
    (compact : ∀ i, (X i).BoundedQuotient)
    (vol : ∀ i, (X i).VolumeBounds lo hi)
    (hc : ∀ i j, i ≠ j → (X i).Comparison (X j) H)
    (hk : ∀ i j, i ≠ j → (X i).Criterion (X j) δ) : Finite (Classes X) := by
  classical
  by_cases hs : Nonempty I
  case neg =>
    have emptyI := not_nonempty_iff.mp hs
    exact Finite.of_surjective (Quotient.mk (markingSetoid X)) Quotient.mk_surjective
  let i₀ : I := Classical.choice hs
  obtain ⟨o, D, hD⟩ := compact i₀
  obtain ⟨z, rfl⟩ := (X i₀).onto o
  obtain ⟨_, hg⟩ := hD ((X i₀).foot z)
  have hf (i j : I) : (X i).Fibres (X j) H := by
    by_cases h : i = j
    · subst j
      intro v w he
      simpa [he] using hH
    exact (hc i j h).diameter
  obtain ⟨_, ht⟩ := finiteness lo hi hl (dist_nonneg.trans hg) hH hd
  exact (ht z (X i₀) X hD (vol i₀) vol (hf i₀) (fun i => hf i i₀) hc hk).1

/-- The comparison hypotheses hold on the diagonal of any given cover
with continuous rays, reversal and the two target comparison properties. -/
theorem diagonal {H : ℝ} (hH : 0 ≤ H) (hs : P.Strong) (hm : P.Midpoint)
    (hr : ∀ n, Continuous (fun v => P.ray v n)) (hf : Continuous A.flip) :
    P.Comparison P H ∧ ∀ δ, P.Criterion P δ := by
  refine ⟨⟨fun _ _ _ => rfl, hs, hm, ?_, hr, hf⟩, fun δ _ => ?_⟩
  · intro v w he
    simpa [he] using hH
  exact ⟨id, fun _ _ => rfl, Function.surjective_id, fun _ _ => rfl, fun _ => rfl⟩
end Cover
end MarkedFibres
