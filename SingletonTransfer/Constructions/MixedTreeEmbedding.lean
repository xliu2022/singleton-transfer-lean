module

public import SingletonTransfer.Constructions.MixedTreeRootEmbedding
public import SingletonTransfer.Hypergraph.GreedyFamily
public import SingletonTransfer.Hypergraph.GeneralCodegree

/-! # Gluing actual root and child copies into one mixed tree embedding -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

open KGraph

universe u

variable {s n f L m : ℕ} {ι : Type u}
  (R : Finset (Fin s → Fin n)) (F : ι → KGraph (s + 1) (Fin f))
  (G : KGraph (s + 1) (Fin m)) (e : Fin L × Fin f ≃ Fin n)

def rootImage (x : Fin s × Fin n → Fin m) : Finset (Fin m) := Finset.univ.image x

def rootNeighborhood (x : Fin s × Fin n → Fin m) (y : R) : Finset (Fin m) :=
  G.neighbors (Finset.univ.image fun i => x (i, y.val i))

def embeddingOfRootAndChildren (ω : RootIndex s L → ι)
    (x : Fin s × Fin n → Fin m) (hx : Function.Injective x)
    (hroot : ∀ b, rootPredicate F G e ω b x)
    (c : R → Σ i, Embedding (F i) G)
    (hinj : Function.Injective (fun p : R × Fin f => (c p.1).2 p.2))
    (havoid : ∀ y v, (c y).2 v ∉ rootImage x)
    (hneigh : ∀ y v, (c y).2 v ∈ rootNeighborhood R G x y) :
    Embedding (graph R F e (Sum.elim ω fun y => (c y).1)) G where
  toFun := Sum.elim x fun p => (c p.1).2 p.2
  injective := by
    intro z w h
    cases z with
    | inl z =>
      cases w with
      | inl w => exact congrArg Sum.inl (hx h)
      | inr w =>
        exfalso
        apply havoid w.1 w.2
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, h⟩
    | inr z =>
      cases w with
      | inl w =>
        exfalso
        apply havoid z.1 z.2
        exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, h.symm⟩
      | inr w => exact congrArg Sum.inr (hinj h)
  map_edge := by
    intro E hE
    rcases Finset.mem_union.mp hE with hE | hE
    · rcases Finset.mem_union.mp hE with hE | hE
      · obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hb
        have hh := (mem_embeddingFunctions.mp (hroot b)).2 D hD
        simpa only [Finset.image_image, Function.comp_def, rootMap, Sum.elim_inl] using hh
      · obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hy
        have hh := (c y).2.map_edge D hD
        simpa only [Finset.image_image, Function.comp_def, childMap, Sum.elim_inr] using hh
    · obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hE
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      have hh := mem_neighbors.mp (hneigh y v)
      simpa only [spoke, Finset.image_insert, rootSupport, Finset.image_image,
        Function.comp_def, childMap, Sum.elim_inl, Sum.elim_inr, rootNeighborhood] using hh

theorem exists_embedding_of_roots (ω : RootIndex s L → ι)
    (x : Fin s × Fin n → Fin m) (hx : Function.Injective x)
    (hroot : ∀ b, rootPredicate F G e ω b x)
    (extend : ∀ y : R, ∀ D : Finset (Fin m), D.card ≤ R.card * f →
      ∃ c : Σ i, Embedding (F i) G,
        (∀ v, c.2 v ∉ rootImage x) ∧
        (∀ v, c.2 v ∈ rootNeighborhood R G x y) ∧ ∀ v, c.2 v ∉ D) :
    ∃ σ : ComponentIndex s L R → ι, Nonempty (Embedding (graph R F e σ) G) := by
  obtain ⟨c, hc, hinj⟩ := exists_disjoint_family_embeddings F G R
    (fun y c => (∀ v, c.2 v ∉ rootImage x) ∧
      ∀ v, c.2 v ∈ rootNeighborhood R G x y)
    (by
      intro y D hD
      obtain ⟨c, hroot, hneigh, hD'⟩ := extend y D (by simpa using hD)
      exact ⟨c, ⟨hroot, hneigh⟩, hD'⟩)
  exact ⟨Sum.elim ω (fun y => (c y).1),
    ⟨embeddingOfRootAndChildren R F G e ω x hx hroot c hinj
      (fun y => (hc y).1) (fun y => (hc y).2)⟩⟩

end SingletonTransfer.MixedTree
