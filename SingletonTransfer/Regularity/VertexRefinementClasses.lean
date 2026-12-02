module

public import SingletonTransfer.Regularity.InitialVertexPartition
public import SingletonTransfer.Regularity.VertexClassRestriction

/-!
# Actual vertex classes refining parent classes

Several new classes may have the same parent. Their actual vertex maps must
still give an injection of the full disjoint union. Cutting each parent by
its old colours supplies such classes, with exact retained and discarded
counts and one common positive block size.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

namespace VertexRefinement

variable {I : Type u} {J : Type v} {V : I → Type w} {W : J → Type z}

/-- The actual parent-tagged image of a vertex in a new class. -/
def vertexMap (τ : J → I) (ι : ∀ j, W j ↪ V (τ j)) : Sigma W → Sigma V :=
  fun x => ⟨τ x.1, ι x.1 x.2⟩

@[simp] theorem vertexMap_fst (τ : J → I) (ι : ∀ j, W j ↪ V (τ j)) (x : Sigma W) :
    (vertexMap τ ι x).1 = τ x.1 := rfl

/-- Disjoint actual subclasses give one injection into the original host. -/
def vertexEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) : Sigma W ↪ Sigma V :=
  ⟨vertexMap τ ι, hι⟩

variable [Fintype J] [∀ j, Fintype (W j)]

/-- All actual retained vertices whose new class lies over one parent. -/
def parentVertices (τ : J → I) (i : I) : Finset (Sigma W) :=
  Finset.univ.filter fun x => τ x.1 = i

@[simp] theorem mem_parentVertices (τ : J → I) (i : I) (x : Sigma W) :
    x ∈ parentVertices (W := W) τ i ↔ τ x.1 = i := by
  simp only [parentVertices, Finset.mem_filter, Finset.mem_univ, true_and]

variable [∀ i, Fintype (V i)]

/-- A parent fibre contains at most the actual vertices in that old class. -/
theorem card_parentVertices_le (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (i : I) :
    (parentVertices (W := W) τ i).card ≤ Fintype.card (V i) := by
  let f : {x : Sigma W // τ x.1 = i} → V i := fun x => x.property ▸ ι x.val.1 x.val.2
  have hf (x : {x : Sigma W // τ x.1 = i}) :
      (⟨i, f x⟩ : Sigma V) = vertexMap τ ι x.val := by
    rcases x with ⟨⟨j, x⟩, hx⟩
    dsimp only at hx
    subst i
    rfl
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply hι
    rw [← hf x, ← hf y, hxy]
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_subtype, parentVertices] using hc

end VertexRefinement

namespace ParentBlocks

variable {I : Type u} {V : I → Type v} {C : Type w}
  [Fintype I] [∀ i, Fintype (V i)] [Fintype C]
  (f : ∀ i, V i → C) (m : ℕ)

/-- Cut each parent separately while retaining every prescribed old colour. -/
def partitions (hm : 0 < m) : ∀ i, InitialVertexPartition ∅ (f i) m :=
  fun i => Classical.choice (nonempty_initialVertexPartition ∅ (f i) hm)

variable {f m}

/-- A child class remembers both its parent and its block number there. -/
abbrev Index (P : ∀ i, InitialVertexPartition ∅ (f i) m) := Σ i, Fin (P i).count

/-- Each new vertex class is an actual subset of its parent class. -/
abbrev VertexClass (P : ∀ i, InitialVertexPartition ∅ (f i) m) (j : Index P) :=
  (P j.1).VertexClass j.2

def parent (P : ∀ i, InitialVertexPartition ∅ (f i) m) : Index P → I := Sigma.fst

def coordinateEmbedding (P : ∀ i, InitialVertexPartition ∅ (f i) m) (j : Index P) :
    VertexClass P j ↪ V (parent P j) := Function.Embedding.subtype _

omit [Fintype I] in
/-- The actual child embeddings are jointly injective, including siblings. -/
theorem vertexMap_injective (P : ∀ i, InitialVertexPartition ∅ (f i) m) :
    Function.Injective (VertexRefinement.vertexMap (parent P) (coordinateEmbedding P)) := by
  rintro ⟨⟨i, j⟩, x⟩ ⟨⟨i', j'⟩, y⟩ hxy
  have hi : i = i' := congrArg Sigma.fst hxy
  subst i'
  have hv : x.val = y.val := sigma_mk_injective hxy
  have hj : (⟨j, x⟩ : Sigma (P i).VertexClass) = ⟨j', y⟩ :=
    (P i).vertexEmbedding.injective hv
  cases hj
  rfl

/-- The child union is represented injectively in the old disjoint union. -/
def vertexEmbedding (P : ∀ i, InitialVertexPartition ∅ (f i) m) :
    Sigma (VertexClass P) ↪ Sigma V :=
  VertexRefinement.vertexEmbedding (parent P) (coordinateEmbedding P) (vertexMap_injective P)

omit [Fintype I] in
@[simp] theorem card_vertexClass (P : ∀ i, InitialVertexPartition ∅ (f i) m) (j : Index P) :
    Fintype.card (VertexClass P j) = m := (P j.1).card_vertexClass j.2

/-- Parent fibres are the disjoint union of precisely that parent's blocks. -/
def parentFiberEquiv (P : ∀ i, InitialVertexPartition ∅ (f i) m) (i : I) :
    {x : Sigma (VertexClass P) // parent P x.1 = i} ≃ Sigma (P i).VertexClass where
  toFun x := by
    rcases x with ⟨⟨⟨i', j⟩, x⟩, hi⟩
    change i' = i at hi
    subst i'
    exact ⟨j, x⟩
  invFun x := ⟨⟨⟨i, x.1⟩, x.2⟩, rfl⟩
  left_inv x := by
    rcases x with ⟨⟨⟨i', j⟩, x⟩, hi⟩
    change i' = i at hi
    subst i'
    rfl
  right_inv x := by rcases x; rfl

theorem card_parentVertices (P : ∀ i, InitialVertexPartition ∅ (f i) m) (i : I) :
    (VertexRefinement.parentVertices (W := VertexClass P) (parent P) i).card =
      (P i).count * m := by
  rw [VertexRefinement.parentVertices, ← Fintype.card_subtype,
    Fintype.card_congr (parentFiberEquiv P i), Fintype.card_sigma]
  simp [(P i).card_vertexClass]

/-- Retained and discarded actual vertices account for every parent exactly. -/
theorem parent_volume_identity (P : ∀ i, InitialVertexPartition ∅ (f i) m) (i : I) :
    (VertexRefinement.parentVertices (W := VertexClass P) (parent P) i).card +
      (P i).exceptional.card = Fintype.card (V i) := by
  rw [card_parentVertices]
  exact (P i).count_mul_size_add_exceptional

/-- The discarded mass is bounded before any actual child classes are chosen. -/
theorem sum_exceptional_card_le (P : ∀ i, InitialVertexPartition ∅ (f i) m) :
    (∑ i, (P i).exceptional.card) ≤ Fintype.card I * Fintype.card C * (m - 1) := by
  calc
    _ ≤ ∑ _i : I, Fintype.card C * (m - 1) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Finset.card_empty, Nat.zero_add] using (P i).exceptional_bound
    _ = _ := by simp [Nat.mul_assoc]

omit [Fintype I] in
theorem coordinate_colour (P : ∀ i, InitialVertexPartition ∅ (f i) m)
    (j : Index P) (x : VertexClass P j) :
    f (parent P j) (coordinateEmbedding P j x) = (P j.1).colour j.2 :=
  (P j.1).block_colour j.2 x.val x.property

end ParentBlocks
end SingletonTransfer.Regularity
