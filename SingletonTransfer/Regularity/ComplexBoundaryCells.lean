module

public import SingletonTransfer.Regularity.ComplexProfiles

/-!
# Actual cells above a fixed lower boundary

Changing the label on a face leaves all proper-subface labels unchanged.
The resulting actual cells partition precisely the original lower domain.
If complete profiles are realized, every one of these cells is nonempty,
so their number is exactly the size of the face alphabet.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a : ℕ → ℕ} [∀ i, Fintype (V i)]

/-- Changing the face's own label does not change its realized lower boundary. -/
theorem lowerDomain_update (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (c : Fin (a X.val.card)) :
    lowerDomain (relation P (Function.update p X c)) X.val =
      lowerDomain (relation P p) X.val := by
  ext x
  rw [mem_lowerDomain_relation_iff, mem_lowerDomain_relation_iff]
  have hne : ∀ Y : ↥(completeFaces (I := I) s), Y.val.card < X.val.card → Y ≠ X := by
    intro Y hcard heq
    subst Y
    exact (lt_irrefl _ hcard)
  constructor <;> intro hx Y hYX hcard
  · simpa only [Function.update_of_ne (hne Y hcard)] using hx Y hYX hcard
  · simpa only [Function.update_of_ne (hne Y hcard)] using hx Y hYX hcard

/-- Each new label cuts its actual fiber inside the same lower domain. -/
theorem relation_update_eq_filter (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (c : Fin (a X.val.card)) :
    relation P (Function.update p X c) X.val =
      (lowerDomain (relation P p) X.val).filter (fun x => P.label X x = c) := by
  rw [relation_eq_filter_lowerDomain, lowerDomain_update]
  simp only [Function.update_self]

theorem relation_update_disjoint (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) {c d : Fin (a X.val.card)} (hcd : c ≠ d) :
    Disjoint (relation P (Function.update p X c) X.val)
      (relation P (Function.update p X d) X.val) := by
  rw [relation_update_eq_filter, relation_update_eq_filter]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hcd ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

/-- The labels cover the actual lower boundary without leaving any holes. -/
theorem biUnion_relation_update (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) :
    Finset.univ.biUnion (fun c : Fin (a X.val.card) =>
      relation P (Function.update p X c) X.val) = lowerDomain (relation P p) X.val := by
  simp_rw [relation_update_eq_filter]
  exact Finset.biUnion_filter_eq_of_maps_to (fun _ _ => Finset.mem_univ _)

/-- All label-cell sizes sum to the size of this exact lower boundary. -/
theorem sum_card_relation_update (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) :
    ∑ c : Fin (a X.val.card), (relation P (Function.update p X c) X.val).card =
      (lowerDomain (relation P p) X.val).card := by
  simp_rw [relation_update_eq_filter]
  simpa only [Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter (lowerDomain (relation P p) X.val)
      Finset.univ (P.label X)

theorem sum_cast_card_relation_update (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) :
    ∑ c : Fin (a X.val.card), ((relation P (Function.update p X c) X.val).card : ℝ) =
      ((lowerDomain (relation P p) X.val).card : ℝ) := by
  exact_mod_cast sum_card_relation_update P p X

/-- A realizing global assignment supplies an actual vertex choice in its cell. -/
theorem relation_update_nonempty_of_fiber_nonempty
    (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (c : Fin (a X.val.card))
    (h : (fiber P (Function.update p X c)).Nonempty) :
    (relation P (Function.update p X c) X.val).Nonempty := by
  rw [fiber_eq_globalDomain] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨LocalVertices.globalRestrict x X.val,
    (LocalVertices.mem_globalDomain _ _ x).mp hx X.val X.property⟩

/-- When all complete profiles are realized, the label map on each actual
lower boundary is surjective onto the whole face alphabet. -/
theorem label_surjective_on_lowerDomain
    (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s))
    (h : ∀ q : Profile I s a, (fiber P q).Nonempty) :
    Function.Surjective
      (fun x : ↥(lowerDomain (relation P p) X.val) => P.label X x.val) := by
  intro c
  obtain ⟨x, hx⟩ := relation_update_nonempty_of_fiber_nonempty P p X c (h _)
  rw [relation_update_eq_filter] at hx
  exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2⟩

/-- Nonempty cells with different labels are distinct actual sets. -/
theorem relation_update_injective
    (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s))
    (h : ∀ c : Fin (a X.val.card), (relation P (Function.update p X c) X.val).Nonempty) :
    Function.Injective (fun c : Fin (a X.val.card) =>
      relation P (Function.update p X c) X.val) := by
  intro c d hcd
  dsimp only at hcd
  obtain ⟨x, hx⟩ := h c
  have hy : x ∈ relation P (Function.update p X d) X.val := by rwa [← hcd]
  rw [relation_update_eq_filter] at hx hy
  exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2

/-- Above every realized boundary there are exactly `a |X|` nonempty cells. -/
theorem card_image_relation_update_of_fibers_nonempty
    (P : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s))
    (h : ∀ q : Profile I s a, (fiber P q).Nonempty) :
    (Finset.univ.image (fun c : Fin (a X.val.card) =>
      relation P (Function.update p X c) X.val)).card = a X.val.card := by
  rw [Finset.card_image_of_injective _ (relation_update_injective P p X
    (fun c => relation_update_nonempty_of_fiber_nonempty P p X c (h _))),
    Finset.card_univ, Fintype.card_fin]

end SingletonTransfer.Regularity.ComplexPartition
