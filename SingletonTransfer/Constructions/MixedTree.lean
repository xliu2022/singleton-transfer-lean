module

public import SingletonTransfer.Constructions.FamilyJoinPartition
public import SingletonTransfer.Constructions.LinearBoxHitter

/-!
# The actual finite mixed-type tree family

Every root block and every child block independently receives a member of
the input family.  A transversal relation supplies the spokes, with all
child vertices retained, including isolates in their input hypergraphs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

open KGraph

universe u v

variable {s n f L : ℕ} {ι : Type u}

abbrev RootIndex (s L : ℕ) := Fin s × Fin L

abbrev ComponentIndex (s L : ℕ) {n : ℕ} (R : Finset (Fin s → Fin n)) :=
  RootIndex s L ⊕ R

abbrev Vertex {s n : ℕ} (R : Finset (Fin s → Fin n)) (f : ℕ) :=
  (Fin s × Fin n) ⊕ (R × Fin f)

variable (R : Finset (Fin s → Fin n))

def rootMap (e : Fin L × Fin f ≃ Fin n) (b : RootIndex s L) (v : Fin f) :
    Vertex R f := Sum.inl (b.1, e (b.2, v))

def childMap (x : R) (v : Fin f) : Vertex R f := Sum.inr (x, v)

theorem rootMap_injective (e : Fin L × Fin f ≃ Fin n) (b : RootIndex s L) :
    Function.Injective (rootMap R e b) := by
  intro v w h
  have he : e (b.2, v) = e (b.2, w) := congrArg Prod.snd (Sum.inl.inj h)
  exact congrArg Prod.snd (e.injective he)

theorem childMap_injective (x : R) : Function.Injective (childMap R x (f := f)) := by
  intro v w h
  exact congrArg Prod.snd (Sum.inr.inj h)

def rootSupport (x : R) : Finset (Vertex R f) :=
  Finset.univ.image fun i => Sum.inl (i, x.val i)

@[simp] theorem mem_rootSupport (x : R) (v : Vertex R f) :
    v ∈ rootSupport R x ↔ ∃ i, Sum.inl (i, x.val i) = v := by
  simp [rootSupport]

theorem card_rootSupport (x : R) : (rootSupport R x (f := f)).card = s := by
  rw [rootSupport, Finset.card_image_of_injective]
  · exact Fintype.card_fin s
  · intro i j h
    exact congrArg Prod.fst (Sum.inl.inj h)

def spoke (x : R) (v : Fin f) : Finset (Vertex R f) :=
  insert (childMap R x v) (rootSupport R x)

@[simp] theorem child_not_mem_rootSupport (x : R) (v : Fin f) :
    childMap R x v ∉ rootSupport R x := by
  simp [childMap, rootSupport]

theorem card_spoke (x : R) (v : Fin f) : (spoke R x v).card = s + 1 := by
  rw [spoke, Finset.card_insert_of_notMem (child_not_mem_rootSupport R x v),
    card_rootSupport]

variable (F : ι → KGraph (s + 1) (Fin f))
  (e : Fin L × Fin f ≃ Fin n) (σ : ComponentIndex s L R → ι)

def rootEdges : Finset (Finset (Vertex R f)) :=
  Finset.univ.biUnion fun b : RootIndex s L =>
    (F (σ (Sum.inl b))).edges.image fun E => E.image (rootMap R e b)

def childEdges : Finset (Finset (Vertex R f)) :=
  Finset.univ.biUnion fun x : R =>
    (F (σ (Sum.inr x))).edges.image fun E => E.image (childMap R x)

def spokeEdges : Finset (Finset (Vertex R f)) :=
  Finset.univ.biUnion fun x : R => Finset.univ.image (spoke R x (f := f))

def graph : KGraph (s + 1) (Vertex R f) where
  edges := rootEdges R F e σ ∪ childEdges R F σ ∪ spokeEdges R
  uniform := by
    intro E hE
    rcases Finset.mem_union.mp hE with hE | hE
    · rcases Finset.mem_union.mp hE with hE | hE
      · obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hb
        rw [Finset.card_image_of_injective _ (rootMap_injective R e b)]
        exact (F (σ (Sum.inl b))).uniform D hD
      · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.card_image_of_injective _ (childMap_injective R x)]
        exact (F (σ (Sum.inr x))).uniform D hD
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hE
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact card_spoke R x v

def rootEmbedding (b : RootIndex s L) :
    Embedding (F (σ (Sum.inl b))) (graph R F e σ) where
  toFun := rootMap R e b
  injective := rootMap_injective R e b
  map_edge E hE := by
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨E, hE, rfl⟩⟩

def childEmbedding (x : R) :
    Embedding (F (σ (Sum.inr x))) (graph R F e σ) where
  toFun := childMap R x
  injective := childMap_injective R x
  map_edge E hE := by
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨E, hE, rfl⟩⟩

theorem spoke_mem (x : R) (v : Fin f) : spoke R x v ∈ (graph R F e σ).edges :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)

@[simp] theorem card_vertex : Fintype.card (Vertex R f) = s * n + R.card * f := by
  simp [Vertex]

theorem graph_has_edge (hs : 0 < s) (hL : 0 < L)
    (hF : ∀ i, (F i).edges.Nonempty) : (graph R F e σ).edges.Nonempty := by
  let b : RootIndex s L := (⟨0, hs⟩, ⟨0, hL⟩)
  obtain ⟨E, hE⟩ := hF (σ (Sum.inl b))
  exact ⟨_, (rootEmbedding R F e σ b).map_edge E hE⟩

end SingletonTransfer.MixedTree
