module

public import SingletonTransfer.Hypergraph.Uniform
public import SingletonTransfer.Palette.Blowup

/-!
# Cloning vertices and lifting homomorphisms

A clone is the actual finite hypergraph whose edges project bijectively onto
old edges. Equal blowups retain every old vertex, including isolated vertices.
An injective choice of copy labels lifts any homomorphism to an embedding.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w

variable {k L : ℕ} {V : Type u} {W : Type v} {U : Type w}

section Clone

variable [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Pull back the edges along a vertex map, keeping only `k`-element sets.
The projection is consequently bijective on each retained edge. -/
def clone (G : KGraph k V) (f : W → V) : KGraph k W where
  edges := Finset.univ.filter (fun e => e.card = k ∧ e.image f ∈ G.edges)
  uniform := by
    intro e he
    exact (Finset.mem_filter.mp he).2.1

omit [DecidableEq W] in
@[simp] theorem mem_clone {G : KGraph k V} {f : W → V} {e : Finset W} :
    e ∈ (G.clone f).edges ↔ e.card = k ∧ e.image f ∈ G.edges := by
  simp [clone]

/-- Forgetting the copy of a vertex preserves each unordered edge. -/
def cloneProjection (G : KGraph k V) (f : W → V) : Hom (G.clone f) G where
  toFun := f
  map_edge := fun _ he => (mem_clone.mp he).2

omit [DecidableEq W] in
@[simp] theorem cloneProjection_apply (G : KGraph k V) (f : W → V) (x : W) :
    cloneProjection G f x = f x := rfl

/-- An injective clone map identifies the clone with an induced copy in the
original graph. -/
def cloneEmbedding (G : KGraph k V) (f : W → V) (hf : Function.Injective f) :
    Embedding (G.clone f) G where
  toHom := cloneProjection G f
  injective := hf

omit [DecidableEq W] in
@[simp] theorem cloneEmbedding_apply (G : KGraph k V) (f : W → V)
    (hf : Function.Injective f) (x : W) : cloneEmbedding G f hf x = f x := rfl

/-- Graph cloning and palette cloning agree on the original clone vertices. -/
@[simp] theorem toPalette_clone [Fintype V] (G : KGraph k V) (f : W → V) :
    (G.clone f).toPalette = G.toPalette.clone f := by
  have htuples : (G.clone f).toPalette.tuples = (G.toPalette.clone f).tuples := by
    ext t
    rw [mem_toPalette, mem_clone, Palette.mem_clone, mem_toPalette, tupleEdge_comp]
    constructor
    · exact And.right
    · intro ht
      refine ⟨tupleEdge_card t ?_, ht⟩
      have hinj : Function.Injective (f ∘ t) :=
        injective_of_tupleEdge_card (by simpa using G.uniform _ ht)
      intro i j hij
      exact hinj (congrArg f hij)
  exact congrArg Palette.mk htuples

/-- An embedding into a clone always projects to a homomorphism. -/
def Embedding.projectClone {F : KGraph k U} {G : KGraph k V}
    {f : W → V} (e : Embedding F (G.clone f)) : Hom F G :=
  (cloneProjection G f).comp e.toHom

@[simp] theorem Embedding.projectClone_apply
    {F : KGraph k U} {G : KGraph k V} {f : W → V}
    (e : Embedding F (G.clone f)) (x : U) : e.projectClone x = f (e x) := rfl

end Clone

section Blowup

variable [Fintype V] [DecidableEq V]

/-- Replace every vertex by `L` labelled copies. The ambient type retains
copies of isolated vertices as well. -/
def blowup (G : KGraph k V) (L : ℕ) : KGraph k (V × Fin L) :=
  G.clone Prod.fst

@[simp] theorem mem_blowup {G : KGraph k V} {e : Finset (V × Fin L)} :
    e ∈ (G.blowup L).edges ↔ e.card = k ∧ e.image Prod.fst ∈ G.edges :=
  mem_clone

/-- The full palette of an equal graph blowup is the equal palette blowup. -/
@[simp] theorem toPalette_blowup (G : KGraph k V) (L : ℕ) :
    (G.blowup L).toPalette = G.toPalette.blowup L :=
  toPalette_clone G Prod.fst

def blowupProjection (G : KGraph k V) (L : ℕ) : Hom (G.blowup L) G :=
  cloneProjection G Prod.fst

@[simp] theorem blowupProjection_apply (G : KGraph k V) (x : V × Fin L) :
    blowupProjection G L x = x.1 := rfl

/-- Using one fixed copy embeds the whole old graph, including isolates. -/
def blowupSection (G : KGraph k V) (label : Fin L) : Embedding G (G.blowup L) where
  toFun := fun x => (x, label)
  map_edge := by
    intro e he
    apply mem_blowup.mpr
    constructor
    · rw [Finset.card_image_of_injective]
      · exact G.uniform _ he
      · intro x y hxy
        exact congrArg Prod.fst hxy
    · simpa only [Finset.image_image, Function.comp_def, Finset.image_id'] using he
  injective := by
    intro x y hxy
    exact congrArg Prod.fst hxy

@[simp] theorem blowupSection_apply (G : KGraph k V) (label : Fin L) (x : V) :
    blowupSection G label x = (x, label) := rfl

/-- Distinct labels separate every source vertex, even if the original
homomorphism identifies vertices that occur in no common edge. -/
def Hom.liftEmbedding {F : KGraph k U} {G : KGraph k V} (f : Hom F G)
    (label : U ↪ Fin L) : Embedding F (G.blowup L) where
  toFun := fun x => (f x, label x)
  map_edge := by
    intro e he
    apply mem_blowup.mpr
    constructor
    · rw [Finset.card_image_of_injective]
      · exact F.uniform _ he
      · intro x y hxy
        exact label.injective (congrArg Prod.snd hxy)
    · simpa only [Finset.image_image, Function.comp_def] using f.map_edge e he
  injective := by
    intro x y hxy
    exact label.injective (congrArg Prod.snd hxy)

@[simp] theorem Hom.liftEmbedding_apply {F : KGraph k U} {G : KGraph k V}
    (f : Hom F G) (label : U ↪ Fin L) (x : U) :
    f.liftEmbedding label x = (f x, label x) := rfl

/-- Projection recovers the original homomorphism from its injective lift. -/
@[simp] theorem Hom.liftEmbedding_projection {F : KGraph k U} {G : KGraph k V}
    (f : Hom F G) (label : U ↪ Fin L) (x : U) :
    blowupProjection G L (f.liftEmbedding label x) = f x := rfl

/-- At least as many copies as source vertices suffice for an injective lift. -/
theorem Hom.nonempty_embedding_blowup [Fintype U]
    {F : KGraph k U} {G : KGraph k V} (f : Hom F G)
    (hL : Fintype.card U ≤ L) : Nonempty (Embedding F (G.blowup L)) := by
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hL : Fintype.card U ≤ Fintype.card (Fin L))
  exact ⟨f.liftEmbedding label⟩

/-- Any embedded copy in any blowup projects to a homomorphism to the base. -/
theorem nonempty_hom_of_embedding_blowup {F : KGraph k U} {G : KGraph k V}
    (h : Nonempty (Embedding F (G.blowup L))) : Nonempty (Hom F G) := by
  obtain ⟨e⟩ := h
  exact ⟨(blowupProjection G L).comp e.toHom⟩

/-- For sufficiently many copies, graph homomorphisms are exactly embeddings
into the equal blowup. The bound counts all source vertices. -/
theorem hom_iff_embedding_blowup [Fintype U]
    (F : KGraph k U) (G : KGraph k V) (hL : Fintype.card U ≤ L) :
    Nonempty (Hom F G) ↔ Nonempty (Embedding F (G.blowup L)) := by
  constructor
  · rintro ⟨f⟩
    exact f.nonempty_embedding_blowup hL
  · exact nonempty_hom_of_embedding_blowup

theorem not_embedding_blowup_iff_not_hom [Fintype U]
    (F : KGraph k U) (G : KGraph k V) (hL : Fintype.card U ≤ L) :
    ¬ Nonempty (Embedding F (G.blowup L)) ↔ ¬ Nonempty (Hom F G) :=
  not_congr (hom_iff_embedding_blowup F G hL).symm

/-- Homomorphism-freeness guarantees embedding-freeness for every blowup,
without any lower bound on the number of copies. -/
theorem not_embedding_blowup_of_not_hom {F : KGraph k U} {G : KGraph k V}
    (h : ¬ Nonempty (Hom F G)) : ¬ Nonempty (Embedding F (G.blowup L)) :=
  fun he => h (nonempty_hom_of_embedding_blowup he)

/-- An edge of a blowup meets each clone class at most once, so its chosen
copies extend to a full transversal of all vertex classes. -/
theorem exists_transversal_of_mem_blowup (G : KGraph k V) (hL : 0 < L)
    {e : Finset (V × Fin L)} (he : e ∈ (G.blowup L).edges) :
    ∃ a : V → Fin L, ∀ x ∈ e, a x.1 = x.2 := by
  classical
  let p : e → V := fun x => x.val.1
  have hp : Function.Injective p := by
    intro x y hxy
    apply Subtype.ext
    exact (blowupProjection G L).injective_on_edge he x.property y.property hxy
  refine ⟨Function.extend p (fun x : e => x.val.2) (fun _ => ⟨0, hL⟩), ?_⟩
  intro x hx
  exact hp.extend_apply _ _ ⟨x, hx⟩

section Transversals

variable [DecidableEq W]

/-- A full injective grid whose every transversal preserves the base edges
gives an actual embedding of the equal blowup. -/
def blowupEmbeddingOfTransversals (G : KGraph k V) (H : KGraph k W) (hL : 0 < L)
    (f : V × Fin L → W) (hf : Function.Injective f)
    (htrans : ∀ a : V → Fin L, ∀ e ∈ G.edges,
      e.image (fun v => f (v, a v)) ∈ H.edges) : Embedding (G.blowup L) H where
  toFun := f
  map_edge := by
    intro e he
    obtain ⟨a, ha⟩ := exists_transversal_of_mem_blowup G hL he
    have hImage : (e.image Prod.fst).image (fun v => f (v, a v)) = e.image f := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro x hx
      change f (x.1, a x.1) = f x
      rw [ha x hx]
    simpa only [hImage] using htrans a _ (mem_blowup.mp he).2
  injective := hf

@[simp] theorem blowupEmbeddingOfTransversals_apply
    (G : KGraph k V) (H : KGraph k W) (hL : 0 < L)
    (f : V × Fin L → W) (hf : Function.Injective f)
    (htrans : ∀ a : V → Fin L, ∀ e ∈ G.edges,
      e.image (fun v => f (v, a v)) ∈ H.edges) (x : V × Fin L) :
    blowupEmbeddingOfTransversals G H hL f hf htrans x = f x := rfl

/-- A homomorphism into the grid's base lifts into its target when each
class has at least as many copies as the entire source vertex type. -/
theorem Hom.nonempty_embedding_of_transversals [Fintype U]
    {F : KGraph k U} {G : KGraph k V} (g : Hom F G)
    (H : KGraph k W) (hL : 0 < L) (hcard : Fintype.card U ≤ L)
    (f : V × Fin L → W) (hf : Function.Injective f)
    (htrans : ∀ a : V → Fin L, ∀ e ∈ G.edges,
      e.image (fun v => f (v, a v)) ∈ H.edges) : Nonempty (Embedding F H) := by
  obtain ⟨e⟩ := g.nonempty_embedding_blowup hcard
  exact ⟨(blowupEmbeddingOfTransversals G H hL f hf htrans).comp e⟩

end Transversals

end Blowup

end SingletonTransfer.KGraph
