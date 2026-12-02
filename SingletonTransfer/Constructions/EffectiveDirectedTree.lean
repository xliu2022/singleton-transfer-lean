module

public import SingletonTransfer.Constructions.DirectedTreeObstruction
public import SingletonTransfer.Constructions.EffectiveMixedTree

/-! A terminating, fully finite directed-tree construction with every choice of input blocks. -/

@[expose] public section

namespace SingletonTransfer

structure FiniteDirectedFamily where
  size : ℕ
  order : ℕ
  size_pos : 0 < size
  order_pos : 0 < order
  relation : Fin size → Palette 3 (Fin order)
  rainbow : ∀ i, (relation i).Rainbow
  has_tuple : ∀ i, (relation i).tuples.Nonempty

namespace DirectedTree

open Palette

abbrev StepIndex (F : FiniteDirectedFamily) := Component F.order → Fin F.size

def effectiveRelation (F : FiniteDirectedFamily) (i : Fin (Fintype.card (StepIndex F))) :
    Palette 3 (Fin (Fintype.card (Vertex F.order))) :=
  (relation F.relation ((MixedTree.encodedEquivFin (StepIndex F)).symm i)).image
    (MixedTree.encodedEquivFin (Vertex F.order))

def step (F : FiniteDirectedFamily) : FiniteDirectedFamily where
  size := Fintype.card (StepIndex F)
  order := Fintype.card (Vertex F.order)
  size_pos := by
    let : Nonempty (StepIndex F) := ⟨fun _ => ⟨0,F.size_pos⟩⟩
    exact Fintype.card_pos
  order_pos := by
    rw [card_vertex]
    have h := F.order_pos
    omega
  relation := effectiveRelation F
  rainbow := fun i => (relation_rainbow F.relation
    ((MixedTree.encodedEquivFin (StepIndex F)).symm i) F.rainbow).image
      (MixedTree.encodedEquivFin (Vertex F.order)).injective
  has_tuple := fun i => (relation_has_tuple F.relation
    ((MixedTree.encodedEquivFin (StepIndex F)).symm i) F.has_tuple).image _

def iterate (F : FiniteDirectedFamily) : ℕ → FiniteDirectedFamily
  | 0 => F
  | q+1 => step (iterate F q)

theorem no_joinPartition_step {ι : Type*} {C : ι → Type*}
    (Base : ∀ i, Palette 3 (C i)) (F : FiniteDirectedFamily) {q : ℕ}
    (hF : ∀ i, ¬ Nonempty (JoinPartition Base (F.relation i) (Fin q))) :
    ∀ i, ¬ Nonempty (JoinPartition Base ((step F).relation i) (Fin (q+1))) := by
  intro i hP
  obtain ⟨P⟩ := hP
  let σ := (MixedTree.encodedEquivFin (StepIndex F)).symm i
  exact no_joinPartition_succ F.relation σ Base hF
    ⟨P.comap (imageEquivEmbedding (relation F.relation σ)
      (MixedTree.encodedEquivFin (Vertex F.order)))⟩

theorem no_joinPartition_iterate (F : FiniteDirectedFamily) (q : ℕ) :
    ∀ i, ¬ Nonempty (JoinPartition F.relation ((iterate F q).relation i) (Fin q)) := by
  induction q with
  | zero =>
    intro i hP
    obtain ⟨P⟩ := hP
    exact P.impossible_with_empty_colors (Embedding.refl (F.relation i))
  | succ q ih => exact no_joinPartition_step F.relation (iterate F q) ih

end DirectedTree
end SingletonTransfer
