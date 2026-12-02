module

public import SingletonTransfer.Regularity.AssignmentFibers
public import SingletonTransfer.Regularity.PartiteBasic

/-!
# Actual embeddings from satisfying cluster assignments

A full assignment chooses a vertex in every source cluster, including
isolated source vertices. If its restrictions satisfy the host-edge
relations, the resulting tagged vertex map is an injective graph embedding.
An injective relabelling of cluster indices is also allowed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {V : I → Type v}

/-- One chosen vertex in every cluster gives an injective tagged vertex map. -/
def globalVertexMap (a : ∀ i, V i) : I ↪ Sigma V where
  toFun i := ⟨i, a i⟩
  inj' _ _ h := congrArg Sigma.fst h

@[simp] theorem globalVertexMap_fst (a : ∀ i, V i) (i : I) :
    (globalVertexMap a i).fst = i := rfl

variable [DecidableEq (Sigma V)]

/-- The image of an index edge is precisely the unordered edge of its restriction. -/
theorem image_globalVertexMap (a : ∀ i, V i) (X : Finset I) :
    X.image (globalVertexMap a) = toEdge (globalRestrict a X) := by
  ext ⟨i, v⟩
  simp only [Finset.mem_image, mem_toEdge, globalRestrict_apply]
  constructor
  · rintro ⟨j, hj, he⟩
    have hji := congrArg Sigma.fst he
    change j = i at hji
    subst j
    exact ⟨hj, sigma_mk_injective he⟩
  · rintro ⟨hi, hv⟩
    exact ⟨i, hi, congrArg (Sigma.mk i) hv⟩

variable {k : ℕ}

/-- Every source vertex is retained; host-edge constraints supply edge preservation. -/
def embeddingOfAssignment (F : KGraph k I) (G : KGraph k (Sigma V))
    (a : ∀ i, V i)
    (ha : ∀ e ∈ F.edges, toEdge (globalRestrict a e) ∈ G.edges) :
    KGraph.Embedding F G where
  toFun := globalVertexMap a
  injective := (globalVertexMap a).injective
  map_edge e he := by
    rw [image_globalVertexMap]
    exact ha e he

@[simp] theorem embeddingOfAssignment_fst (F : KGraph k I) (G : KGraph k (Sigma V))
    (a : ∀ i, V i) (ha : ∀ e ∈ F.edges, toEdge (globalRestrict a e) ∈ G.edges) (i : I) :
    (embeddingOfAssignment F G a ha i).fst = i := rfl

section Finite

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (V i)]

/-- A satisfying global assignment produces an actual embedding with the
identity cluster projection, including all isolated source vertices. -/
theorem exists_embedding_of_globalDomain_nonempty
    (F : KGraph k I) (G : KGraph k (Sigma V))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I))
    (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e, toEdge a ∈ G.edges)
    (h : (globalDomain R H).Nonempty) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = i := by
  obtain ⟨a, ha⟩ := h
  have hedge (e : Finset I) (he : e ∈ F.edges) :
      toEdge (globalRestrict a e) ∈ G.edges :=
    hhost e he _ ((mem_globalDomain R H a).mp ha e (hFH he))
  exact ⟨embeddingOfAssignment F G a hedge, fun _ => rfl⟩

theorem nonempty_embedding_of_globalDomain_nonempty
    (F : KGraph k I) (G : KGraph k (Sigma V))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I))
    (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e, toEdge a ∈ G.edges)
    (h : (globalDomain R H).Nonempty) : Nonempty (KGraph.Embedding F G) := by
  obtain ⟨f, _⟩ := exists_embedding_of_globalDomain_nonempty F G R H hFH hhost h
  exact ⟨f⟩

/-- A positive real-valued count is enough to invoke the actual embedding construction. -/
theorem exists_embedding_of_globalDomain_card_pos
    (F : KGraph k I) (G : KGraph k (Sigma V))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I))
    (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e, toEdge a ∈ G.edges)
    (h : (0 : ℝ) < (globalDomain R H).card) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = i :=
  exists_embedding_of_globalDomain_nonempty F G R H hFH hhost
    (Finset.card_pos.mp (Nat.cast_pos.mp h))

end Finite

section Reindex

variable {J : Type w} {W : J → Type v}

/-- Embed the disjoint union of selected clusters into the full host vertex type. -/
def clusterEmbedding (φ : I ↪ J) : Sigma (fun i => W (φ i)) ↪ Sigma W where
  toFun z := ⟨φ z.fst, z.snd⟩
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := φ.injective (congrArg Sigma.fst h)
    subst j
    have hxy : x = y := sigma_mk_injective h
    subst y
    rfl

@[simp] theorem clusterEmbedding_fst (φ : I ↪ J) (z : Sigma (fun i => W (φ i))) :
    (clusterEmbedding φ z).fst = φ z.fst := rfl

variable [DecidableEq (Sigma W)]

/-- The same assignment construction works along any injective cluster map. -/
def embeddingOfIndexedAssignment (F : KGraph k I) (G : KGraph k (Sigma W))
    (φ : I ↪ J) (a : ∀ i, W (φ i))
    (ha : ∀ e ∈ F.edges,
      (toEdge (globalRestrict a e)).image (clusterEmbedding φ) ∈ G.edges) :
    KGraph.Embedding F G where
  toFun i := clusterEmbedding φ (globalVertexMap a i)
  injective := (clusterEmbedding φ).injective.comp (globalVertexMap a).injective
  map_edge e he := by
    change e.image ((clusterEmbedding φ) ∘ (globalVertexMap a)) ∈ G.edges
    rw [← Finset.image_image, image_globalVertexMap]
    exact ha e he

@[simp] theorem embeddingOfIndexedAssignment_fst (F : KGraph k I) (G : KGraph k (Sigma W))
    (φ : I ↪ J) (a : ∀ i, W (φ i))
    (ha : ∀ e ∈ F.edges,
      (toEdge (globalRestrict a e)).image (clusterEmbedding φ) ∈ G.edges) (i : I) :
    (embeddingOfIndexedAssignment F G φ a ha i).fst = φ i := rfl

variable [DecidableEq I] [Fintype I]

/-- Nonempty actual relation domains give an embedding over the prescribed
injective index map, without discarding isolated source vertices. -/
theorem exists_indexed_embedding_of_globalDomain_nonempty
    (F : KGraph k I) (G : KGraph k (Sigma W)) (φ : I ↪ J)
    [∀ i, Fintype (W (φ i))]
    (R : ∀ Y : Finset I, Finset (LocalVertices (fun i => W (φ i)) Y))
    (H : Finset (Finset I)) (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e,
      (toEdge a).image (clusterEmbedding φ) ∈ G.edges)
    (h : (globalDomain R H).Nonempty) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = φ i := by
  obtain ⟨a, ha⟩ := h
  have hedge (e : Finset I) (he : e ∈ F.edges) :
      (toEdge (globalRestrict a e)).image (clusterEmbedding φ) ∈ G.edges :=
    hhost e he _ ((mem_globalDomain R H a).mp ha e (hFH he))
  exact ⟨embeddingOfIndexedAssignment F G φ a hedge, fun _ => rfl⟩

theorem exists_indexed_embedding_of_globalDomain_card_pos
    (F : KGraph k I) (G : KGraph k (Sigma W)) (φ : I ↪ J)
    [∀ i, Fintype (W (φ i))]
    (R : ∀ Y : Finset I, Finset (LocalVertices (fun i => W (φ i)) Y))
    (H : Finset (Finset I)) (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e,
      (toEdge a).image (clusterEmbedding φ) ∈ G.edges)
    (h : (0 : ℝ) < (globalDomain R H).card) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = φ i :=
  exists_indexed_embedding_of_globalDomain_nonempty F G φ R H hFH hhost
    (Finset.card_pos.mp (Nat.cast_pos.mp h))

end Reindex

end LocalVertices
end SingletonTransfer.Regularity
