module

public import SingletonTransfer.Hypergraph.RootFaceLabels

/-!
# Witnesses for the face compiler's label alternatives

These bridges turn ordered template blocks into unordered witnesses. All-star
copies can be composed with actual graph embeddings and transported back from
a relabelled source. Two repeated coordinates on a tuple block give two
different faces of its mapped edge.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z x

variable {k q : ℕ} {V : Type u} {W : Type v} {U : Type w}

/-- A copy with all source faces labelled `none` is in particular an all-star
copy on the source edge-faces. -/
theorem allStarCopy_of_all_faces [DecidableEq W]
    {F : KGraph k V} {H : KGraph k W}
    {ρ : Face (k - 1) W → Option (Fin q)} (f : Embedding F H)
    (hnone : ∀ s : Face (k - 1) V, ρ (Face.map ⟨f, f.injective⟩ s) = none) :
    AllStarCopy F H ρ :=
  ⟨f, fun _ _ s _ => hnone s⟩

/-- Restrict an all-star copy along any actual source embedding. -/
theorem AllStarCopy.precomp [DecidableEq W] [DecidableEq U]
    {F : KGraph k V} {G : KGraph k W} {H : KGraph k U}
    {ρ : Face (k - 1) U → Option (Fin q)}
    (hstar : AllStarCopy G H ρ) (g : Embedding F G) : AllStarCopy F H ρ := by
  obtain ⟨f, hf⟩ := hstar
  refine ⟨f.comp g, ?_⟩
  intro e he s hs
  have hsubset : (Face.map ⟨g, g.injective⟩ s).val ⊆ e.image g := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_image.mpr ⟨y, hs hy, rfl⟩
  have h := hf (e.image g) (g.map_edge e he) (Face.map ⟨g, g.injective⟩ s) hsubset
  have hcomp : (⟨g, g.injective⟩ : V ↪ W).trans ⟨f, f.injective⟩ =
      (⟨f.comp g, (f.comp g).injective⟩ : V ↪ U) := by
    apply Function.Embedding.ext
    intro x
    rfl
  simpa only [Face.map_comp, hcomp] using h

/-- Return from a relabelled source to the original graph, including all
isolated vertices. -/
theorem AllStarCopy.of_relabel [DecidableEq W] [DecidableEq U]
    {F : KGraph k V} {H : KGraph k U}
    {ρ : Face (k - 1) U → Option (Fin q)} (e : V ≃ W)
    (hstar : AllStarCopy (F.relabel e) H ρ) : AllStarCopy F H ρ :=
  hstar.precomp (F.relabelEmbedding e)

/-- A relabelled template block with all faces labelled `none` supplies an
all-star copy of the original input graph. -/
theorem allStarCopy_of_relabel_all_faces [DecidableEq W] [DecidableEq U]
    {F : KGraph k V} {H : KGraph k U}
    {ρ : Face (k - 1) U → Option (Fin q)} (e : V ≃ W)
    (f : Embedding (F.relabel e) H)
    (hnone : ∀ s : Face (k - 1) W, ρ (Face.map ⟨f, f.injective⟩ s) = none) :
    AllStarCopy F H ρ :=
  (allStarCopy_of_all_faces f hnone).of_relabel e

/-- Repeated coordinates of the mapped deletion tuple give an unordered
repeated-root witness. Only the source edge needs an order. -/
theorem repeatedRoot_of_mapped_faceTuple [LinearOrder W]
    (H : KGraph k V) (ρ : Face (k - 1) V → Option (Fin q))
    (f : W ↪ V) (e : Finset W) (he : e.card = k)
    (hmap : e.map f ∈ H.edges) {i j : Fin k} {r : Fin q} (hij : i ≠ j)
    (hi : ρ (Face.map f (faceTuple e he i)) = some r)
    (hj : ρ (Face.map f (faceTuple e he j)) = some r) : RepeatedRoot H ρ := by
  refine ⟨e.map f, hmap, Face.map f (faceTuple e he i),
    Face.map f (faceTuple e he j), r, ?_, ?_, ?_, hi, hj⟩
  · exact Finset.map_subset_map.mpr (faceTuple_subset e he i)
  · exact Finset.map_subset_map.mpr (faceTuple_subset e he j)
  · intro h
    exact hij (faceTuple_injective e he ((Face.map f).injective h))

/-- The `k`-vertex ordered tuple block version used by the compiler. -/
theorem repeatedRoot_of_orderEmbedding [LinearOrder V]
    (H : KGraph k V) (ρ : Face (k - 1) V → Option (Fin q))
    (f : Fin k ↪o V) (he : Finset.univ.map f.toEmbedding ∈ H.edges)
    {i j : Fin k} {r : Fin q} (hij : i ≠ j)
    (hi : ρ (Face.map f.toEmbedding (faceTuple Finset.univ (by simp) i)) = some r)
    (hj : ρ (Face.map f.toEmbedding (faceTuple Finset.univ (by simp) j)) = some r) :
    RepeatedRoot H ρ :=
  repeatedRoot_of_mapped_faceTuple H ρ f.toEmbedding Finset.univ (by simp) he hij hi hj

/-- A repeated root already identifies an actual host edge. -/
theorem RepeatedRoot.edges_nonempty {H : KGraph k V}
    {ρ : Face (k - 1) V → Option (Fin q)} (h : RepeatedRoot H ρ) :
    H.edges.Nonempty := by
  obtain ⟨e, he, _⟩ := h
  exact ⟨e, he⟩

/-- A copied source edge is an actual host edge. -/
theorem AllStarCopy.edges_nonempty [DecidableEq W]
    {F : KGraph k V} {H : KGraph k W}
    {ρ : Face (k - 1) W → Option (Fin q)} (h : AllStarCopy F H ρ)
    (hF : F.edges.Nonempty) : H.edges.Nonempty := by
  obtain ⟨f, _⟩ := h
  obtain ⟨e, he⟩ := hF
  exact ⟨e.image f, f.map_edge e he⟩

/-- The label dichotomy forces an edge, including when the family index
type is empty. No positivity hypothesis on the arity is needed here. -/
theorem edges_nonempty_of_rootFace_dichotomy [DecidableEq V]
    {ι : Type z} {C : ι → Type x}
    (F : ∀ i, KGraph k (C i)) (H : KGraph k V)
    (hF : ∀ i, (F i).edges.Nonempty)
    (hlabels : ∀ ρ : Face (k - 1) V → Option (Fin q),
      RepeatedRoot H ρ ∨ ∃ i, AllStarCopy (F i) H ρ) : H.edges.Nonempty := by
  rcases hlabels (fun _ => none) with h | ⟨i, h⟩
  · exact h.edges_nonempty
  · exact h.edges_nonempty (hF i)

end SingletonTransfer.KGraph
