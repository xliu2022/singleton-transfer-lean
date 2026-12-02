module

public import SingletonTransfer.Constructions.EffectiveLinearHitter
public import SingletonTransfer.Constructions.MixedTree
public import Mathlib.Data.Finset.Sort

/-!
# An explicit effective finite mixed-tree construction

The hitter is selected by a terminating finite search. Vertices and choices
are enumerated in the order of their natural-number encodings, so the
entire output is an ordinary finite object depending only on the input.
-/

@[expose] public section

namespace SingletonTransfer

/-- A nonempty finite edge family with a common positive labelled order. -/
structure FiniteEdgeFamily (k : ℕ) where
  size : ℕ
  order : ℕ
  size_pos : 0 < size
  order_pos : 0 < order
  graph : Fin size → KGraph k (Fin order)
  has_edge : ∀ i, (graph i).edges.Nonempty

namespace MixedTree

def encodedEquivFin (A : Type*) [Fintype A] [Encodable A] : A ≃ Fin (Fintype.card A) := by
  let : LinearOrder A := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (Fintype.orderIsoFinOfCardEq A rfl).symm.toEquiv

def blockCount (s f : ℕ) : ℕ :=
  8 * LinearBoxHitter.sampleMultiplier s f * s ^ 2 * f ^ s + 1

theorem blockCount_pos (s f : ℕ) : 0 < blockCount s f := Nat.zero_lt_succ _

def blockEquiv (s f : ℕ) :
    Fin (blockCount s f) × Fin f ≃ Fin (LinearBoxHitter.hitterOrder s f) :=
  finProdFinEquiv.trans (finCongr (by
    change blockCount s f * f = f * blockCount s f
    exact Nat.mul_comm _ _))

def effectiveRelation (s f : ℕ) (hs : 0 < s) (hf : 0 < f) :=
  LinearBoxHitter.effectiveHitter s f hs hf

theorem effectiveRelation_spec (s f : ℕ) (hs : 0 < s) (hf : 0 < f) :
    LinearBoxHitter.IsHitter f (effectiveRelation s f hs hf) :=
  LinearBoxHitter.effectiveHitter_spec s f hs hf

abbrev StepIndex {s : ℕ} (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s) :=
  ComponentIndex s (blockCount s F.order) (effectiveRelation s F.order hs F.order_pos) → Fin F.size

abbrev StepVertex {s : ℕ} (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s) :=
  Vertex (effectiveRelation s F.order hs F.order_pos) F.order

def effectiveGraph {s : ℕ} (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s)
    (i : Fin (Fintype.card (StepIndex F hs))) :
    KGraph (s + 1) (Fin (Fintype.card (StepVertex F hs))) :=
  (graph (effectiveRelation s F.order hs F.order_pos) F.graph (blockEquiv s F.order)
    ((encodedEquivFin (StepIndex F hs)).symm i)).relabel (encodedEquivFin (StepVertex F hs))

def step {s : ℕ} (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s) : FiniteEdgeFamily (s + 1) where
  size := Fintype.card (StepIndex F hs)
  order := Fintype.card (StepVertex F hs)
  size_pos := by
    let inst : Nonempty (StepIndex F hs) := ⟨fun _ => ⟨0, F.size_pos⟩⟩
    exact Fintype.card_pos
  order_pos := by
    rw [card_vertex]
    exact (Nat.mul_pos hs (LinearBoxHitter.hitterOrder_pos F.order_pos)).trans_le
      (Nat.le_add_right _ _)
  graph := effectiveGraph F hs
  has_edge := by
    intro i
    exact (graph_has_edge (effectiveRelation s F.order hs F.order_pos) F.graph
      (blockEquiv s F.order) ((encodedEquivFin (StepIndex F hs)).symm i)
      hs (blockCount_pos s F.order) F.has_edge).image _

def iterate {s : ℕ} (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s) :
    ℕ → FiniteEdgeFamily (s + 1)
  | 0 => F
  | q + 1 => step (iterate F hs q) hs

end MixedTree

end SingletonTransfer
