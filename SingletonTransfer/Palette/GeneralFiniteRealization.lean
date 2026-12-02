module

public import SingletonTransfer.Palette.BoundedFaceCatalogueDecision
public import SingletonTransfer.Palette.CoreFaceRealization
public import SingletonTransfer.Hypergraph.CategoricalProduct

/-!
# Executable realizations, products and join-partition certificates

All searches in this file range over actual finite types. The resulting
graphs agree with the face realizations and categorical products used in
the density proof, including all isolated vertices.
-/

@[expose] public section

namespace SingletonTransfer

open Finset

universe u v w z

namespace FacePalette

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)] [∀ J, DecidableEq (C J)]
  {U : Type w} [Fintype U] [DecidableEq U]

def finiteRealizationAllows (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) (E : Finset U) : Prop :=
  E.card = k ∧ ∃ p : Profile C, ∃ e : Face k A,
    E.image type = e.val ∧ restrict C p e ∈ P.allowed e ∧
      ∀ (J : ProperFace k A) (S : Finset U),
        S ⊆ E → S.image type = J.val → labels S J = p J

instance (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) (E : Finset U) :
    Decidable (P.finiteRealizationAllows type labels E) := by
  haveI (p : Profile C) : Decidable (∀ (J : ProperFace k A) (S : Finset U),
      S ⊆ E → S.image type = J.val → labels S J = p J) := by infer_instance
  haveI (p : Profile C) (e : Face k A) : Decidable
      (E.image type = e.val ∧ restrict C p e ∈ P.allowed e ∧
        ∀ (J : ProperFace k A) (S : Finset U),
          S ⊆ E → S.image type = J.val → labels S J = p J) := by infer_instance
  unfold finiteRealizationAllows
  infer_instance

omit [∀ J, Fintype (C J)] [∀ J, DecidableEq (C J)] [Fintype U] [DecidableEq U] in
theorem finiteRealizationAllows_iff (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) (E : Finset U) :
    P.finiteRealizationAllows type labels E ↔ P.RealizationAllows type labels E := by
  constructor
  · rintro ⟨hc, p, e, he, hp, hlabels⟩
    refine ⟨hc, p, ?_, hlabels⟩
    rw [he]
    exact (P.mem_graphOfProfile p e).mpr hp
  · rintro ⟨hc, p, hp, hlabels⟩
    let e : Face k A := ⟨E.image type, (P.graphOfProfile p).uniform _ hp⟩
    exact ⟨hc, p, e, rfl, (P.mem_graphOfProfile p e).mp hp, hlabels⟩

def finiteRealizationGraph (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) : KGraph k U where
  edges := univ.filter (P.finiteRealizationAllows type labels)
  uniform := fun _ h => (mem_filter.mp h).2.1

omit [DecidableEq U] in
theorem finiteRealizationGraph_eq (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) :
    P.finiteRealizationGraph type labels = P.realizationGraph type labels := by
  apply KGraph.ext
  ext E
  simp only [finiteRealizationGraph, mem_filter, mem_univ, true_and,
    finiteRealizationAllows_iff, mem_realizationGraph]

end FacePalette

namespace CoreFacePalette

variable {s : ℕ} {B : Type u} {A : Type v} {U : Type w}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype U] [DecidableEq U]
  {C : ProperFace (s + 1) A → Type z}
  [∀ J, Fintype (C J)] [∀ J, DecidableEq (C J)]

def finiteRealizationGraph (P : CoreFacePalette s B A C) (type : U → A)
    (labels : Finset U → FacePalette.Profile C) : KGraph (s + 1) (B ⊕ U) where
  edges := (P.core.edges.image (fun E => E.disjSum (∅ : Finset U))) ∪
    ((P.aux.finiteRealizationGraph type labels).edges.image
      (fun E => (∅ : Finset B).disjSum E)) ∪
    ((univ : Finset (Face s B)).biUnion fun S =>
      (univ.filter fun u => type u ∈ P.links S).image (fun u => S.val.disjSum {u}))
  uniform := by
    intro E hE
    apply (P.realizationGraph type labels).uniform E
    change E ∈ _ ∪ _ ∪ _
    simpa only [FacePalette.finiteRealizationGraph_eq] using hE

theorem finiteRealizationGraph_eq (P : CoreFacePalette s B A C) (type : U → A)
    (labels : Finset U → FacePalette.Profile C) :
    P.finiteRealizationGraph type labels = P.realizationGraph type labels := by
  apply KGraph.ext
  simp only [finiteRealizationGraph, realizationGraph,
    FacePalette.finiteRealizationGraph_eq]

end CoreFacePalette

namespace KGraph

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- A total executable product, also defined when the factor index is empty. -/
def finiteProduct (G : ∀ i, KGraph k (V i)) : KGraph k (∀ i, V i) where
  edges := (univ.filter fun t : Fin k → ∀ i, V i => Function.Injective t ∧
    ∀ i, tupleEdge (fun j => t j i) ∈ (G i).edges).image tupleEdge
  uniform := by
    intro E hE
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hE
    exact tupleEdge_card t (mem_filter.mp ht).2.1

theorem finiteProduct_eq_pi [Nonempty I] (G : ∀ i, KGraph k (V i)) :
    finiteProduct G = pi G := by
  classical
  apply KGraph.ext
  ext E
  constructor
  · intro hE
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hE
    exact (mem_tupleEdge_pi G t).mpr (mem_filter.mp ht).2.2
  · intro hE
    let t := enumerate E ((pi G).uniform E hE)
    have ht : tupleEdge t = E := tupleEdge_enumerate _ _
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ht⟩
    · exact injective_of_tupleEdge_card (ht ▸ (pi G).uniform E hE)
    · exact (mem_tupleEdge_pi G t).mp (ht.symm ▸ hE)

variable {J : Type w} [Fintype J] {B : J → Type z}
  [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  {W : Type*} [Fintype W] [DecidableEq W]
  {R : Type*} [Fintype R] [DecidableEq R]

def finiteJoinPartitionTest (F : ∀ j, KGraph k (B j)) (G : KGraph k W) (R : Type*)
    [Fintype R] : Prop :=
  ∃ χ : W → Option R,
    (∀ a (E : Finset W), E ∈ G.edges → ¬ ∀ v ∈ E, χ v = some a) ∧
    ∀ j (f : B j → W), Function.Injective f →
      (∀ E ∈ (F j).edges, E.image f ∈ G.edges) → ∃ v, χ (f v) ≠ none

instance (F : ∀ j, KGraph k (B j)) (G : KGraph k W) :
    Decidable (finiteJoinPartitionTest F G R) := by
  haveI (χ : W → Option R) : Decidable (∀ j (f : B j → W),
      Function.Injective f → (∀ E ∈ (F j).edges, E.image f ∈ G.edges) →
        ∃ v, χ (f v) ≠ none) := by infer_instance
  unfold finiteJoinPartitionTest
  infer_instance

omit [Fintype J] [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  [Fintype W] [DecidableEq R] in
theorem finiteJoinPartitionTest_iff (F : ∀ j, KGraph k (B j)) (G : KGraph k W) :
    finiteJoinPartitionTest F G R ↔ Nonempty (JoinPartition F G R) := by
  constructor
  · rintro ⟨χ, hindependent, hdata⟩
    exact ⟨⟨χ, hindependent, fun j f => hdata j f f.injective f.map_edge⟩⟩
  · rintro ⟨P⟩
    exact ⟨P.color, P.independent,
      fun j f hinj hmap => P.data_free j ⟨⟨f, hmap⟩, hinj⟩⟩

end KGraph
end SingletonTransfer
