module

public import SingletonTransfer.Hypergraph.AnchoredLinks
public import SingletonTransfer.Hypergraph.CategoricalProduct
public import SingletonTransfer.Weighted.InjectionAnchorEvents

/-! # Actual punctured product sections and their completed hyperedges -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel

universe u v

variable {ι : Type u} {V : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {m : ℕ}

def puncturedSection (U : Finset (∀ i, V i)) (a : ∀ i, Fin m ↪ V i) :
    Finset (∀ i, remaining (a i)) := by
  classical
  exact Finset.univ.filter fun x => (fun i => (x i).val) ∈ U

@[simp] theorem mem_puncturedSection (U : Finset (∀ i, V i)) (a : ∀ i, Fin m ↪ V i)
    (x : ∀ i, remaining (a i)) :
    x ∈ puncturedSection U a ↔ (fun i => (x i).val) ∈ U := by
  classical
  simp [puncturedSection]

def anchoredCompletion (a : ∀ i, Fin m ↪ V i)
    (x y : ∀ i, remaining (a i)) : Fin (m + 2) → ∀ i, V i :=
  Fin.cons (fun i => (x i).val) (Fin.cons (fun i => (y i).val) (point a))

omit [Fintype ι] [DecidableEq ι] in
theorem anchoredCompletion_coordinate (a : ∀ i, Fin m ↪ V i)
    (x y : ∀ i, remaining (a i)) (i : ι) :
    (fun j => anchoredCompletion a x y j i) =
      Fin.cons (x i).val (Fin.cons (y i).val (a i)) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem anchoredCompletion_mem (a : ∀ i, Fin m ↪ V i)
    (x y : ∀ i, remaining (a i)) (U : Finset (∀ i, V i))
    (ha : ∀ j, point a j ∈ U) (hx : (fun i => (x i).val) ∈ U)
    (hy : (fun i => (y i).val) ∈ U) (j : Fin (m + 2)) :
    anchoredCompletion a x y j ∈ U := by
  cases j using Fin.cases with
  | zero => exact hx
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hy
    | succ j => exact ha j

variable [Nonempty ι]

theorem anchoredCompletion_edge_iff (G : ∀ i, KGraph (m + 2) (V i))
    (a : ∀ i, Fin m ↪ V i) (x y : ∀ i, remaining (a i)) :
    tupleEdge (anchoredCompletion a x y) ∈ (pi G).edges ↔
      ∀ i, (G i).anchoredLink (a i) (x i) (y i) := by
  rw [mem_tupleEdge_pi]
  simp only [anchoredCompletion_coordinate, tupleEdge_cons]
  rfl

theorem Independent.punctured_link {G : ∀ i, KGraph (m + 2) (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi G).Independent U)
    (a : ∀ i, Fin m ↪ V i) (ha : ∀ j, point a j ∈ U) :
    GraphExpansion.Independent (GraphExpansion.piRelation (fun i => (G i).anchoredLink (a i)))
      (puncturedSection U a) := by
  intro x hx y hy hxy
  have hedge := (anchoredCompletion_edge_iff G a x y).2 hxy
  apply hU (tupleEdge (anchoredCompletion a x y)) hedge
  intro v hv
  obtain ⟨j, rfl⟩ := mem_tupleEdge.mp hv
  exact anchoredCompletion_mem a x y U ha ((mem_puncturedSection U a x).1 hx)
    ((mem_puncturedSection U a y).1 hy) j

end SingletonTransfer.KGraph
