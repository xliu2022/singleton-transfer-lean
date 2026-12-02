module

public import SingletonTransfer.Palette.LabelledPatternNetwork
public import SingletonTransfer.Density.WeightedPartiteRemoval

/-!
# Pulling actual partite deletions back to ordered palette tuples

A deleted local edge assignment deletes each of its source tuple orderings.
Reindexing by the actual tuple bijection preserves its probability exactly.
The finite union costs at most the number of source tuples times the total
network deletion, and every surviving labelled homomorphism would be an
actual surviving full partite copy.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Regularity WeightedPartite WeightedKernel
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I]
  {X : Type v} [Fintype X] [DecidableEq X] {L : Type w}

/-- Every source ordering of every actually deleted local edge assignment. -/
def patternDeletedTuples (P : Palette k I) (hP : P.Rainbow)
    (R S : Network k I X) : Finset (Fin k → X) :=
  Finset.univ.biUnion fun t : P.tuples =>
    (R (patternTupleFace P hP t) \ S (patternTupleFace P hP t)).image
      (fun a => a ∘ patternTupleEquiv P hP t)

/-- Delete the corresponding actual ordered tuples from the original host. -/
def patternDelete (P : Palette k I) (hP : P.Rainbow) (Q : Palette k X)
    (R S : Network k I X) : Palette k X :=
  ⟨Q.tuples \ patternDeletedTuples P hP R S⟩

omit [Fintype I] [Fintype X] in
theorem patternDelete_subset (P : Palette k I) (hP : P.Rainbow) (Q : Palette k X)
    (R S : Network k I X) : (patternDelete P hP Q R S).tuples ⊆ Q.tuples :=
  Finset.sdiff_subset

omit [Fintype I] in
theorem mass_patternTuple_image (P : Palette k I) (hP : P.Rainbow)
    (t : P.tuples) (T : Finset ((patternTupleFace P hP t).val → X))
    {μ : X → ℝ} (hμ : IsProbabilityWeight μ) :
    mass (piWeight (fun _ : Fin k => μ))
      (T.image (fun a => a ∘ patternTupleEquiv P hP t)) =
        mass (piWeight (fun _ : (patternTupleFace P hP t).val => μ)) T := by
  symm
  apply mass_equiv_comp (fun _ : (patternTupleFace P hP t).val => μ)
    (fun _ => hμ) (patternTupleEquiv P hP t) T
  intro a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · intro ha
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
    have hba : b = a := by
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        congrFun he ((patternTupleEquiv P hP t).symm i)
    exact hba ▸ hb

theorem mass_patternDeletedTuples_le (P : Palette k I) (hP : P.Rainbow)
    (R S : Network k I X) {μ : X → ℝ} (hμ : IsProbabilityWeight μ) :
    mass (piWeight (fun _ : Fin k => μ)) (patternDeletedTuples P hP R S) ≤
      (P.tuples.card : ℝ) * editCost R S μ := by
  have hnonneg : ∀ x : Fin k → X, 0 ≤ piWeight (fun _ : Fin k => μ) x :=
    (isProbabilityWeight_pi (fun _ : Fin k => hμ)).1
  apply (mass_biUnion_le hnonneg Finset.univ _).trans
  calc
    _ = ∑ t : P.tuples, mass (piWeight (fun _ : (patternTupleFace P hP t).val => μ))
        (R (patternTupleFace P hP t) \ S (patternTupleFace P hP t)) := by
      apply Finset.sum_congr rfl
      intro t _
      exact mass_patternTuple_image P hP t _ hμ
    _ ≤ ∑ _t : P.tuples, editCost R S μ := by
      apply Finset.sum_le_sum
      intro t _
      unfold editCost
      exact Finset.single_le_sum (fun (e : Face k I) _ => mass_nonneg
        (isProbabilityWeight_pi (fun _ : e.val => hμ)).1 (R e \ S e))
          (Finset.mem_univ (patternTupleFace P hP t))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]

theorem mass_patternDelete_le (P : Palette k I) (hP : P.Rainbow) (Q : Palette k X)
    (R S : Network k I X) {μ : X → ℝ} (hμ : IsProbabilityWeight μ) :
    mass (piWeight (fun _ : Fin k => μ))
      (Q.tuples \ (patternDelete P hP Q R S).tuples) ≤
      (P.tuples.card : ℝ) * editCost R S μ := by
  apply (mass_mono (isProbabilityWeight_pi (fun _ : Fin k => hμ)).1 ?_).trans
    (mass_patternDeletedTuples_le P hP R S hμ)
  intro t ht
  obtain ⟨htQ, htminus⟩ := Finset.mem_sdiff.mp ht
  by_contra hn
  exact htminus (Finset.mem_sdiff.mpr ⟨htQ, hn⟩)

/-- A surviving genuine labelled homomorphism would survive in every repaired
edge-part, contradicting the actual copy-free network. -/
theorem labelledHomCopies_patternDelete_eq_empty
    (P : Palette k I) (hP : P.Rainbow) (hfull : P.FullTupleSupport)
    (ℓ : I → L) (Q : Palette k X) (ρ : X → L)
    (S : Network k I X)
    (hfree : copies (unorderedPattern P hP) S = ∅) :
    labelledHomCopies P ℓ
      (patternDelete P hP Q (labelledPatternNetwork P ℓ Q ρ) S) ρ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨hmap, hlabels⟩ := (mem_labelledHomCopies P ℓ _ ρ f).mp hf
  have hbase : f ∈ labelledHomCopies P ℓ Q ρ :=
    (mem_labelledHomCopies P ℓ Q ρ f).mpr
      ⟨fun t ht => (Finset.mem_sdiff.mp (hmap t ht)).1, hlabels⟩
  have hcopy : f ∈ copies (unorderedPattern P hP) (labelledPatternNetwork P ℓ Q ρ) := by
    rw [copies_labelledPatternNetwork P hP hfull]
    exact hbase
  have hsurvive : f ∈ copies (unorderedPattern P hP) S := by
    apply (mem_copies _ _ _).mpr
    intro e he
    obtain ⟨t, ht, hte⟩ := (mem_unorderedPattern P hP e.val).mp he
    let tt : P.tuples := ⟨t, ht⟩
    have heq : e = patternTupleFace P hP tt := Subtype.ext hte.symm
    subst e
    let a : (patternTupleFace P hP tt).val → X := fun i => f i.val
    have ha : a ∈ labelledPatternNetwork P ℓ Q ρ (patternTupleFace P hP tt) :=
      (mem_copies _ _ _).mp hcopy _ he
    by_contra hnot
    have hdeleted : f ∘ t ∈ patternDeletedTuples P hP
        (labelledPatternNetwork P ℓ Q ρ) S := by
      apply Finset.mem_biUnion.mpr
      refine ⟨tt, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, hnot⟩, rfl⟩
    exact (Finset.mem_sdiff.mp (hmap t ht)).2 hdeleted
  rw [hfree] at hsurvive
  exact Finset.notMem_empty _ hsurvive

end SingletonTransfer.Palette
