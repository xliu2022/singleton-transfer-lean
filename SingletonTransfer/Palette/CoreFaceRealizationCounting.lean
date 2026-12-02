module

public import SingletonTransfer.Palette.CoreFaceRealization

/-!
# Extending counted auxiliary realizations while fixing an exact core

Each auxiliary embedding is joined to the same prescribed core embedding.
Disjointness from the core and containment in the literal mixed neighborhoods
give an embedding of the full realization. The extension map is injective, so
the number of auxiliary embeddings is preserved exactly.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreFacePalette

open Finset

universe u v w z y

variable {s : ℕ} {B : Type u} {A : Type v} {U : Type w} {V : Type z}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype U] [DecidableEq U] [DecidableEq V]
  {C : ProperFace (s + 1) A → Type y}

omit [Fintype B] [DecidableEq B] [Fintype U] [DecidableEq U] in
private theorem image_disjSum_elim (S : Finset B) (T : Finset U)
    (f : B → V) (g : U → V) :
    (S.disjSum T).image (Sum.elim f g) = S.image f ∪ T.image g := by
  ext v
  simp only [mem_image, Sum.exists, inl_mem_disjSum, inr_mem_disjSum,
    Sum.elim_inl, Sum.elim_inr, mem_union]

def fixedCoreExtension (P : CoreFacePalette s B A C)
    {type : U → A} {labels : Finset U → FacePalette.Profile C}
    {G : KGraph (s + 1) V} (f : KGraph.Embedding P.core G)
    (g : KGraph.Embedding (P.aux.realizationGraph type labels) G)
    (hdisjoint : ∀ b u, f b ≠ g u)
    (hmixed : ∀ (S : Face s B) (u : U), type u ∈ P.links S →
      insert (g u) (S.val.image f) ∈ G.edges) :
    KGraph.Embedding (P.realizationGraph type labels) G where
  toFun := Sum.elim f g
  injective := Sum.elim_injective.mpr ⟨f.injective, g.injective, hdisjoint⟩
  map_edge := by
    intro E hE
    rcases (P.mem_realizationGraph type labels E).mp hE with
      ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩ | ⟨S, u, hu, rfl⟩
    · simpa only [image_disjSum_elim, image_empty, union_empty] using f.map_edge S hS
    · simpa only [image_disjSum_elim, image_empty, empty_union] using g.map_edge S hS
    · simpa only [image_disjSum_elim, image_singleton, union_singleton] using hmixed S u hu

@[simp] theorem fixedCoreExtension_core (P : CoreFacePalette s B A C)
    {type : U → A} {labels : Finset U → FacePalette.Profile C}
    {G : KGraph (s + 1) V} (f : KGraph.Embedding P.core G)
    (g : KGraph.Embedding (P.aux.realizationGraph type labels) G)
    (hd : ∀ b u, f b ≠ g u)
    (hm : ∀ (S : Face s B) (u : U), type u ∈ P.links S →
      insert (g u) (S.val.image f) ∈ G.edges) (b : B) :
    P.fixedCoreExtension f g hd hm (Sum.inl b) = f b := rfl

@[simp] theorem fixedCoreExtension_aux (P : CoreFacePalette s B A C)
    {type : U → A} {labels : Finset U → FacePalette.Profile C}
    {G : KGraph (s + 1) V} (f : KGraph.Embedding P.core G)
    (g : KGraph.Embedding (P.aux.realizationGraph type labels) G)
    (hd : ∀ b u, f b ≠ g u)
    (hm : ∀ (S : Face s B) (u : U), type u ∈ P.links S →
      insert (g u) (S.val.image f) ∈ G.edges) (u : U) :
    P.fixedCoreExtension f g hd hm (Sum.inr u) = g u := rfl

private theorem embedding_ext {k : ℕ} {X : Type*} [DecidableEq X]
    {F : KGraph k X} {G : KGraph k V} {f g : KGraph.Embedding F G}
    (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases f with
      | mk f hf =>
        cases g with
        | mk g hg =>
          have he : f = g := funext h
          cases he
          rfl

theorem exists_fixedCoreExtension_family (P : CoreFacePalette s B A C)
    {type : U → A} {labels : Finset U → FacePalette.Profile C}
    {G : KGraph (s + 1) V} (f : KGraph.Embedding P.core G)
    (E : Finset (KGraph.Embedding (P.aux.realizationGraph type labels) G))
    (hdisjoint : ∀ g ∈ E, ∀ b u, f b ≠ g u)
    (hmixed : ∀ g ∈ E, ∀ (S : Face s B) (u : U), type u ∈ P.links S →
      insert (g u) (S.val.image f) ∈ G.edges) :
    ∃ D : Finset (KGraph.Embedding (P.realizationGraph type labels) G),
      D.card = E.card ∧ (∀ h ∈ D, ∀ b, h (Sum.inl b) = f b) ∧
      ∀ h ∈ D, ∃ g ∈ E, ∀ u, h (Sum.inr u) = g u := by
  classical
  let ext : E → KGraph.Embedding (P.realizationGraph type labels) G :=
    fun g => P.fixedCoreExtension f g.val (hdisjoint g.val g.property)
      (hmixed g.val g.property)
  have hinj : Function.Injective ext := by
    intro g h he
    apply Subtype.ext
    apply embedding_ext
    intro u
    exact congrArg (fun v : KGraph.Embedding (P.realizationGraph type labels) G =>
      v (Sum.inr u)) he
  refine ⟨E.attach.image ext, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_attach]
  · intro h hh b
    obtain ⟨g, _, rfl⟩ := mem_image.mp hh
    rfl
  · intro h hh
    obtain ⟨g, _, rfl⟩ := mem_image.mp hh
    exact ⟨g.val, g.property, fun _ => rfl⟩

theorem exists_fixedCoreExtension_family_of_classes
    (P : CoreFacePalette s B A C)
    {type : U → A} {labels : Finset U → FacePalette.Profile C}
    {G : KGraph (s + 1) V} (f : KGraph.Embedding P.core G)
    (classes : A → Finset V)
    (E : Finset (KGraph.Embedding (P.aux.realizationGraph type labels) G))
    (hclass : ∀ g ∈ E, ∀ u, g u ∈ classes (type u))
    (hpins : ∀ a b, f b ∉ classes a)
    (hlinks : ∀ (S : Face s B) a, a ∈ P.links S →
      ∀ v ∈ classes a, insert v (S.val.image f) ∈ G.edges) :
    ∃ D : Finset (KGraph.Embedding (P.realizationGraph type labels) G),
      D.card = E.card ∧ (∀ h ∈ D, ∀ b, h (Sum.inl b) = f b) ∧
      ∀ h ∈ D, ∃ g ∈ E, ∀ u, h (Sum.inr u) = g u := by
  apply P.exists_fixedCoreExtension_family f E
  · intro g hg b u he
    exact hpins (type u) b (he ▸ hclass g hg u)
  · intro g hg S u hu
    exact hlinks S (type u) hu (g u) (hclass g hg u)

end SingletonTransfer.CoreFacePalette
