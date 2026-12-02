module

public import SingletonTransfer.Theorems.DenseCopies
public meta import SingletonTransfer.Theorems.DenseCopies

/-!
Small executable checks of actual graph clones, copy functions and isolated
vertices. The evaluations are not used as proofs. The normalization examples
below are separate kernel-checked equalities.
-/

@[expose] public section

open SingletonTransfer

namespace Phase10FiniteChecks

def oneEdgeWithIsolate : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    decide

def doubleGraph := oneEdgeWithIsolate.blowup 2

def collapseIsolate : KGraph.Hom oneEdgeWithIsolate oneEdgeWithIsolate where
  toFun := fun x => if x = 3 then 0 else x
  map_edge := by
    intro e he
    simp only [oneEdgeWithIsolate, Finset.mem_singleton] at he
    subst e
    decide

-- The two copies of the isolated vertex remain in the eight-vertex type.
#eval Fintype.card (Fin 4 × Fin 2)
#eval doubleGraph.edges.card
#eval (oneEdgeWithIsolate.clone (Fin.castLEEmb (by decide : 3 ≤ 4))).edges.card

-- The isolated source vertex participates in every injective copy count.
#eval (KGraph.embeddingFunctions oneEdgeWithIsolate oneEdgeWithIsolate).card
#eval (KGraph.embeddingFunctions oneEdgeWithIsolate doubleGraph).card

-- Equal base images are separated by labels in the actual lifted function.
#eval collapseIsolate.liftEmbedding (Function.Embedding.refl (Fin 4)) 0
#eval collapseIsolate.liftEmbedding (Function.Embedding.refl (Fin 4)) 3

-- Exact rational values of the two normalizations.
#eval (oneEdgeWithIsolate.edges.card : ℚ) / (4 : ℕ).choose 3
#eval (doubleGraph.edges.card : ℚ) / (8 : ℕ).choose 3
#eval ((3 : ℕ).factorial : ℚ) * oneEdgeWithIsolate.edges.card / (4 : ℚ) ^ 3
#eval ((3 : ℕ).factorial : ℚ) * doubleGraph.edges.card / (8 : ℚ) ^ 3

private theorem double_edges_card : doubleGraph.edges.card = 8 := by decide

example : oneEdgeWithIsolate.edgeDensity = (1 / 4 : ℝ) := by
  norm_num [KGraph.edgeDensity, oneEdgeWithIsolate]

example : doubleGraph.edgeDensity = (1 / 7 : ℝ) := by
  have hchoose : Nat.choose 8 3 = 56 := by decide
  norm_num [KGraph.edgeDensity, double_edges_card, hchoose]

example : oneEdgeWithIsolate.uniformValue = (3 / 32 : ℝ) := by
  rw [KGraph.uniformValue_eq]
  norm_num [oneEdgeWithIsolate]

example : doubleGraph.uniformValue = (3 / 32 : ℝ) := by
  rw [KGraph.uniformValue_eq, double_edges_card]
  norm_num

-- A nullary edge survives a blowup with no vertices or copy labels.
def nullaryEdge : KGraph 0 (Fin 0) where
  edges := {∅}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    rfl

#eval (nullaryEdge.blowup 0).edges.card
#eval Fintype.card (Fin 0 × Fin 0)
#eval ((nullaryEdge.blowup 0).edges.card : ℚ) / (0 : ℕ).choose 0

example : nullaryEdge.edgeDensity = 1 := by
  norm_num [KGraph.edgeDensity, nullaryEdge]

end Phase10FiniteChecks
