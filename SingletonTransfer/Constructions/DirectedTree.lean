module

public import SingletonTransfer.Constructions.DirectedJoinPartition
public import SingletonTransfer.Palette.CompletionSampling

/-! A finite directed tree with two root blocks and a private child at every root pair. -/

@[expose] public section

namespace SingletonTransfer.DirectedTree

open Palette

universe u
variable {f : ℕ} {ι : Type u}

abbrev Component (f : ℕ) := Fin 2 ⊕ (Fin f × Fin f)
abbrev Vertex (f : ℕ) := (Fin 2 × Fin f) ⊕ ((Fin f × Fin f) × Fin f)

def rootMap (b : Fin 2) (v : Fin f) : Vertex f := Sum.inl (b,v)
def childMap (p : Fin f × Fin f) (v : Fin f) : Vertex f := Sum.inr (p,v)

theorem rootMap_injective (b : Fin 2) : Function.Injective (rootMap (f := f) b) := by
  intro x y h
  exact congrArg Prod.snd (Sum.inl.inj h)

theorem childMap_injective (p : Fin f × Fin f) : Function.Injective (childMap p) := by
  intro x y h
  exact congrArg Prod.snd (Sum.inr.inj h)

def spoke (p : Fin f × Fin f) (v : Fin f) : Fin 3 → Vertex f :=
  ![rootMap 0 p.1,rootMap 1 p.2,childMap p v]

theorem spoke_injective (p : Fin f × Fin f) (v : Fin f) : Function.Injective (spoke p v) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spoke,rootMap,childMap]

variable (F : ι → Palette 3 (Fin f)) (σ : Component f → ι)

def rootTuples : Finset (Fin 3 → Vertex f) :=
  Finset.univ.biUnion fun b : Fin 2 =>
    (F (σ (Sum.inl b))).tuples.image (fun t => rootMap b ∘ t)

def childTuples : Finset (Fin 3 → Vertex f) :=
  Finset.univ.biUnion fun p : Fin f × Fin f =>
    (F (σ (Sum.inr p))).tuples.image (fun t => childMap p ∘ t)

def spokeTuples : Finset (Fin 3 → Vertex f) :=
  Finset.univ.biUnion fun p : Fin f × Fin f => Finset.univ.image (spoke p)

def relation : Palette 3 (Vertex f) :=
  ⟨rootTuples F σ ∪ childTuples F σ ∪ spokeTuples⟩

def rootEmbedding (b : Fin 2) : Embedding (F (σ (Sum.inl b))) (relation F σ) where
  toFun := rootMap b
  injective := rootMap_injective b
  map_tuple := by
    intro t ht
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_image.mpr ⟨t,ht,rfl⟩⟩

def childEmbedding (p : Fin f × Fin f) : Embedding (F (σ (Sum.inr p))) (relation F σ) where
  toFun := childMap p
  injective := childMap_injective p
  map_tuple := by
    intro t ht
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,Finset.mem_image.mpr ⟨t,ht,rfl⟩⟩

theorem spoke_mem (p : Fin f × Fin f) (v : Fin f) : spoke p v ∈ (relation F σ).tuples :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨p,Finset.mem_univ _,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩)

theorem relation_rainbow (hF : ∀ i, (F i).Rainbow) : (relation F σ).Rainbow := by
  intro t ht
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
      exact (rootMap_injective b).comp (hF _ s hs)
    · obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
      exact (childMap_injective p).comp (hF _ s hs)
  · obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
    exact spoke_injective p v

theorem relation_has_tuple (hF : ∀ i, (F i).tuples.Nonempty) :
    (relation F σ).tuples.Nonempty := by
  obtain ⟨t,ht⟩ := hF (σ (Sum.inl 0))
  exact ⟨_,(rootEmbedding F σ 0).map_tuple t ht⟩

@[simp] theorem card_vertex : Fintype.card (Vertex f) = 2*f+f*f*f := by
  simp only [Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

end SingletonTransfer.DirectedTree
