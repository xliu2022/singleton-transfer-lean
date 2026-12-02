module

public import SingletonTransfer.Density.PinnedPatterns

/-! Actual completion neighborhoods after deleting the fixed core, and their sampled guard counts. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

open Palette TestSystem Finset
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {K : Type u} {V : Type v} [Fintype K] [Fintype V]

def remainingSet (f : K ↪ V) (S : Finset V) : Finset (Remaining f) :=
  univ.filter fun v => v.val ∈ S

theorem card_le_remainingSet_add_core (f : K ↪ V) (S : Finset V) :
    S.card ≤ (remainingSet f S).card+Fintype.card K := by
  let C := univ.image f
  let D := (remainingSet f S).image Subtype.val
  have hcover : S ⊆ D ∪ C := by
    intro v hv
    by_cases hc : v ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hc
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨k,mem_univ _,rfl⟩))
    · let w : Remaining f := ⟨v,hc⟩
      have hw : w ∈ remainingSet f S := mem_filter.mpr ⟨mem_univ _,hv⟩
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨w,hw,rfl⟩))
  have hD : D.card ≤ (remainingSet f S).card := card_image_le
  have hC : C.card ≤ Fintype.card K := by
    simpa only [C,card_univ] using (card_image_le (f := f) (s := (univ : Finset K)))
  exact (card_le_card hcover).trans ((card_union_le D C).trans (Nat.add_le_add hD hC))

def pinnedNeighbors (P : Palette 3 V) (f : K ↪ V) (t : Fin 3 × PinPattern K)
    (z : Fin 2 → Remaining f) : Finset (Remaining f) :=
  remainingSet f (P.completionPairSet t.1 (fillPinPattern t.2 f z))

theorem pinnedNeighbors_lower (P : Palette 3 V) (f : K ↪ V) {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hP : P.HasMinCodegree ((a+2*ε)*Fintype.card V))
    (hcore : (Fintype.card K : ℝ) ≤ ε*Fintype.card V)
    (t : Fin 3 × PinPattern K) (z : Fin 2 → Remaining f) (hz : Function.Injective z) :
    (a+ε)*(Fintype.card (Remaining f) : ℝ) ≤ (pinnedNeighbors P f t z).card := by
  have hcompletion := hP t.1
    (fillPinPattern t.2 f z ∘ (finSuccAboveEquiv t.1).symm)
    ((fillPinPattern_injective t.2 f z hz).comp (finSuccAboveEquiv t.1).symm.injective)
  have hdelete : ((P.completionPairSet t.1 (fillPinPattern t.2 f z)).card : ℝ) ≤
      ((pinnedNeighbors P f t z).card : ℝ)+Fintype.card K := by
    exact_mod_cast card_le_remainingSet_add_core f (P.completionPairSet t.1 (fillPinPattern t.2 f z))
  have hscale : (Fintype.card (Remaining f) : ℝ) ≤ Fintype.card V := by
    have h : Fintype.card (Remaining f) ≤ Fintype.card V := by
      rw [remaining_card]
      exact Nat.sub_le _ _
    exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left hscale (add_nonneg ha hε)
  change (a+2*ε)*(Fintype.card V : ℝ) ≤
    (P.completionPairSet t.1 (fillPinPattern t.2 f z)).card at hcompletion
  nlinarith only [hcompletion,hdelete,hcore,hm]

theorem outsideHits_le_joined_guard {m : ℕ} (P : Palette 3 V) (f : K ↪ V)
    (g : Fin m ↪ Remaining f) (s : Fin 3) (x : OtherPositions s → K ⊕ Fin m)
    (p : PinPattern K) (e : Fin 2 ↪ Fin m)
    (hrep : ∀ i, x (finSuccAboveEquiv s i) =
      match p.val i with | some k => Sum.inl k | none => Sum.inr (e i)) :
    outsideHits e g (pinnedNeighbors P f (s,p)) ≤
      (univ.filter fun j : Fin m => completeTuple s x (Sum.inr j) ∈
        (P.clone (joinedCoreEmbedding f g)).tuples).card := by
  have hp : fillPinPattern p f (g ∘ e) ∘ (finSuccAboveEquiv s).symm =
      joinedCoreEmbedding f g ∘ x := by
    rw [fillPinPattern_joined f g (x ∘ finSuccAboveEquiv s) p e hrep]
    funext i
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  unfold outsideHits
  apply card_le_card_of_injOn Subtype.val
  · intro j hj
    have h := (mem_filter.mp hj).2
    change g j.val ∈ remainingSet f (P.completionPairSet s (fillPinPattern p f (g ∘ e))) at h
    have h' := (mem_filter.mp h).2
    rw [completionPairSet,mem_completionSet,hp] at h'
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    apply mem_clone.mpr
    rw [completeTuple_comp]
    exact h'
  · intro j _ l _ h
    exact Subtype.ext h

end SingletonTransfer.SamplingProbability
