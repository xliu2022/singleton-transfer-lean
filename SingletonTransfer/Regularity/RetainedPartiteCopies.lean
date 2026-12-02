module

public import SingletonTransfer.Regularity.EmbeddedPartiteGraph
public import SingletonTransfer.Regularity.NestedHostRetention
public import SingletonTransfer.Hypergraph.PartiteCopies

/-!
# Part-preserving copies through actual retained vertex embeddings

A small original discard budget retains a vertex over every original
part. A partite copy in the cleaned original host then lifts to the fine
partite graph, including isolated target vertices. Conversely, every
counted fine copy of the prescribed types gives a distinct original
partite copy. Both passages use actual vertex functions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open PartiteComplex LocalVertices VertexRefinement

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] {V : I → Type v}
  [∀ i, Fintype (V i)]
  {J : Type w} [Fintype J] {W : J → Type z} [∀ j, Fintype (W j)] {k n : ℕ}

/-- A discard budget smaller than one whole original part retains every
parent, even when the target has isolated vertices. -/
theorem parent_surjective_of_small_discard
    (embed : Sigma W ↪ Sigma V) (parent : J → I)
    (hparent : ∀ x, (embed x).fst = parent x.fst)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    {ρ : ℝ} (hρ : ρ * Fintype.card I < 1)
    (hdiscard : ((embeddingDiscard embed).card : ℝ) ≤ ρ * Fintype.card (Sigma V)) :
    Function.Surjective parent := by
  intro i
  by_contra hnot
  let A : Finset (Sigma V) := Finset.univ.image (fun v : V i => Sigma.mk i v)
  have hA : A.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => sigma_mk_injective h),
      Finset.card_univ, hsize]
  have hsub : A ⊆ embeddingDiscard embed := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    apply (mem_embeddingDiscard _ _).mpr
    rintro ⟨y, hy⟩
    apply hnot
    exact ⟨y.fst, (hparent y).symm.trans (congrArg Sigma.fst hy)⟩
  have hcard : (n : ℝ) ≤ (embeddingDiscard embed).card := by
    rw [← hA]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  have htotal : Fintype.card (Sigma V) = Fintype.card I * n := by
    rw [Fintype.card_sigma]
    simp only [hsize, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  rw [htotal, Nat.cast_mul] at hdiscard
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith only [hcard, hdiscard, hρ, hnR]

variable [∀ j, Nonempty (W j)]

omit [Fintype I] [∀ i, Fintype (V i)] in
/-- Partite copies in the embedded cleaned host lift to actual fine
copies; unused target vertices are placed in retained vertices of their parts. -/
theorem lift_partiteEmbedding_to_retained
    (embed : Sigma W ↪ Sigma V) (parent : J → I)
    (hparent : ∀ x, (embed x).fst = parent x.fst) (hsurj : Function.Surjective parent)
    (R : ∀ e : Face k J, Finset (LocalVertices W e.val))
    (F : KGraph k I) (f : KGraph.Embedding F (embeddedPartiteGraph embed R))
    (hf : ∀ i, (f i).fst = i) :
    ∃ g : KGraph.Embedding F (partiteGraph R), ∀ i, parent (g i).fst = i := by
  have hex (i : I) : ∃ y : Sigma W, parent y.fst = i ∧
      ∀ X ∈ F.edges, i ∈ X → embed y = f i := by
    by_cases hinc : ∃ X ∈ F.edges, i ∈ X
    · obtain ⟨X, hX, hi⟩ := hinc
      obtain ⟨e, x, _hx, hE⟩ :=
        (mem_embeddedPartiteGraph embed R _).mp (f.map_edge X hX)
      have hfi : f i ∈ (toEdge x).image embed := by
        rw [hE]
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
      obtain ⟨y, _hy, hyi⟩ := Finset.mem_image.mp hfi
      exact ⟨y, (hparent y).symm.trans ((congrArg Sigma.fst hyi).trans (hf i)),
        fun _ _ _ => hyi⟩
    · obtain ⟨j, hj⟩ := hsurj i
      exact ⟨⟨j, Classical.arbitrary _⟩, hj, fun X hX hi => (hinc ⟨X, hX, hi⟩).elim⟩
  choose g hgparent hgedge using hex
  have hginj : Function.Injective g := by
    intro i j hij
    rw [← hgparent i, ← hgparent j, hij]
  have hedge (X : Finset I) (hX : X ∈ F.edges) : X.image g ∈ (partiteGraph R).edges := by
    apply (image_mem_embeddedPartiteGraph embed R _).mp
    have heq : (X.image g).image embed = X.image f := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro i hi
      exact hgedge i X hX hi
    rw [heq]
    exact f.map_edge X hX
  exact ⟨{ toFun := g, injective := hginj, map_edge := hedge }, hgparent⟩

omit [∀ j, Nonempty (W j)] in
/-- A counted family of fine embeddings with prescribed parent types
injects into the actual original part-preserving copy functions. -/
theorem card_typedEmbeddings_le_partiteEmbeddingFunctions
    [DecidableEq (Sigma W)]
    (embed : Sigma W ↪ Sigma V) (parent : J → I)
    (hparent : ∀ x, (embed x).fst = parent x.fst)
    (F : KGraph k I) (G : KGraph k (Sigma V))
    (typeMap : I → J) (htype : ∀ i, parent (typeMap i) = i)
    (E : Finset (KGraph.Embedding F (G.clone embed)))
    (hE : ∀ f ∈ E, ∀ i, (f i).fst = typeMap i) :
    E.card ≤ (KGraph.partiteEmbeddingFunctions F G).card := by
  let mapCopy (f : KGraph.Embedding F (G.clone embed)) : I → Sigma V := fun i => embed (f i)
  have hinj : Function.Injective mapCopy := by
    intro f g hfg
    have hfun : f.toFun = g.toFun := funext (fun i => embed.injective (congrFun hfg i))
    rcases f with ⟨⟨f, hf⟩, hfi⟩
    rcases g with ⟨⟨g, hg⟩, hgi⟩
    cases hfun
    rfl
  have hsub : E.image mapCopy ⊆ KGraph.partiteEmbeddingFunctions F G := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    apply KGraph.mem_partiteEmbeddingFunctions.mpr
    refine ⟨embed.injective.comp g.injective, ?_, ?_⟩
    · intro X hX
      have h := (KGraph.mem_clone.mp (g.map_edge X hX)).2
      simpa only [Finset.image_image, mapCopy, Function.comp_def] using h
    · intro i
      change (embed (g i)).fst = i
      rw [hparent, hE g hg i, htype]
  rw [← Finset.card_image_of_injective E hinj]
  exact Finset.card_le_card hsub

end SingletonTransfer.Regularity
