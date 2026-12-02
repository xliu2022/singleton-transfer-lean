module

public import SingletonTransfer.Palette.RootPatternCounts
public import SingletonTransfer.Density.PartiteNetwork
public import SingletonTransfer.Weighted.EquivMass

/-!
# Actual labelled palette patterns as partite hypergraph networks

Every unordered source edge imposes all of its ordered tuple relations and
the labels of its incident colours. Full tuple support makes the resulting
network copies exactly the genuine label-preserving palette homomorphisms.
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

/-- The actual unordered source hypergraph obtained from its rainbow tuples. -/
def unorderedPattern (P : Palette k I) (hP : P.Rainbow) : KGraph k I where
  edges := P.tuples.image KGraph.tupleEdge
  uniform := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact KGraph.tupleEdge_card t (hP t ht)

omit [Fintype I] in
@[simp] theorem mem_unorderedPattern (P : Palette k I) (hP : P.Rainbow) (e : Finset I) :
    e ∈ (unorderedPattern P hP).edges ↔
      ∃ t ∈ P.tuples, KGraph.tupleEdge t = e := Finset.mem_image

omit [Fintype I] in
theorem unorderedPattern_nonempty (P : Palette k I) (hP : P.Rainbow)
    (hne : P.tuples.Nonempty) : (unorderedPattern P hP).edges.Nonempty := by
  obtain ⟨t, ht⟩ := hne
  exact ⟨KGraph.tupleEdge t, (mem_unorderedPattern P hP _).mpr ⟨t, ht, rfl⟩⟩

/-- The actual index face supporting a specified source tuple. -/
def patternTupleFace (P : Palette k I) (hP : P.Rainbow) (t : P.tuples) : Face k I :=
  ⟨KGraph.tupleEdge t.val, KGraph.tupleEdge_card t.val (hP t.val t.property)⟩

/-- The tuple positions enumerate their actual source face bijectively. -/
def patternTupleEquiv (P : Palette k I) (hP : P.Rainbow) (t : P.tuples) :
    Fin k ≃ (patternTupleFace P hP t).val :=
  KGraph.enumerationEquiv _ (KGraph.tupleEdge_card t.val (hP t.val t.property)) ⟨t.val, rfl⟩

omit [Fintype I] in
@[simp] theorem patternTupleEquiv_val (P : Palette k I) (hP : P.Rainbow)
    (t : P.tuples) (i : Fin k) : (patternTupleEquiv P hP t i).val = t.val i := rfl

/-- All actual edge assignments preserving every source ordering and label. -/
def labelledPatternNetwork (P : Palette k I) (ℓ : I → L)
    (Q : Palette k X) (ρ : X → L) : Network k I X := fun e =>
  Finset.univ.filter fun a =>
    (∀ i : e.val, ρ (a i) = ℓ i.val) ∧
      ∀ t : Fin k → e.val, (Subtype.val ∘ t) ∈ P.tuples → (a ∘ t) ∈ Q.tuples

omit [Fintype I] in
@[simp] theorem mem_labelledPatternNetwork (P : Palette k I) (ℓ : I → L)
    (Q : Palette k X) (ρ : X → L) (e : Face k I) (a : e.val → X) :
    a ∈ labelledPatternNetwork P ℓ Q ρ e ↔
      (∀ i : e.val, ρ (a i) = ℓ i.val) ∧
        ∀ t : Fin k → e.val, (Subtype.val ∘ t) ∈ P.tuples → (a ∘ t) ∈ Q.tuples := by
  simp only [labelledPatternNetwork, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Full support retains every source label, so network copies are exactly
the actual labelled palette homomorphisms, including noninjective maps. -/
theorem copies_labelledPatternNetwork (P : Palette k I) (hP : P.Rainbow)
    (hfull : P.FullTupleSupport) (ℓ : I → L) (Q : Palette k X) (ρ : X → L) :
    copies (unorderedPattern P hP) (labelledPatternNetwork P ℓ Q ρ) =
      labelledHomCopies P ℓ Q ρ := by
  ext f
  rw [mem_copies, mem_labelledHomCopies]
  constructor
  · intro hf
    constructor
    · intro t ht
      let tt : P.tuples := ⟨t, ht⟩
      let e := patternTupleFace P hP tt
      have he : e.val ∈ (unorderedPattern P hP).edges :=
        (mem_unorderedPattern P hP _).mpr ⟨t, ht, rfl⟩
      have ha := (mem_labelledPatternNetwork P ℓ Q ρ e _).mp (hf e he)
      exact ha.2 (patternTupleEquiv P hP tt) ht
    · intro v
      obtain ⟨t, ht, i, rfl⟩ := hfull v
      let tt : P.tuples := ⟨t, ht⟩
      let e := patternTupleFace P hP tt
      have he : e.val ∈ (unorderedPattern P hP).edges :=
        (mem_unorderedPattern P hP _).mpr ⟨t, ht, rfl⟩
      exact ((mem_labelledPatternNetwork P ℓ Q ρ e _).mp (hf e he)).1
        (patternTupleEquiv P hP tt i)
  · rintro ⟨hmap, hlabels⟩ e _he
    apply (mem_labelledPatternNetwork P ℓ Q ρ e _).mpr
    refine ⟨fun i => hlabels i.val, ?_⟩
    intro t ht
    exact hmap (Subtype.val ∘ t) ht

theorem copyDensity_labelledPatternNetwork (P : Palette k I) (hP : P.Rainbow)
    (hfull : P.FullTupleSupport) (ℓ : I → L) (Q : Palette k X) (ρ : X → L)
    (μ : X → ℝ) :
    copyDensity (unorderedPattern P hP) (labelledPatternNetwork P ℓ Q ρ) μ =
      labelledHomDensity P ℓ Q ρ μ := by
  rw [copyDensity, labelledHomDensity, copies_labelledPatternNetwork P hP hfull]

end SingletonTransfer.Palette
