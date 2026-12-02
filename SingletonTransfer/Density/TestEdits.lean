module

public import SingletonTransfer.Density.Test

/-! # The exact ordered-test cost of deleting unordered edges -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def edgeDifference (G H : KGraph k V) : KGraph k V where
  edges := G.edges \ H.edges
  uniform := fun e he => G.uniform e (Finset.mem_sdiff.mp he).1

theorem edgeDifference_toPalette (G H : KGraph k V) :
    (G.edgeDifference H).toPalette.tuples = G.toPalette.tuples \ H.toPalette.tuples := by
  ext x
  simp [edgeDifference, mem_toPalette]

/-- Every deleted unordered edge contributes exactly `k!` possible orderings,
and therefore at most `k!` tuples to any test domain. -/
theorem test_edgeCount_le_add_deletions (G H : KGraph k V) (S : TestSystem k)
    (Q : TestSystem.Relations S V) :
    TestSystem.edgeCount G S Q ≤ TestSystem.edgeCount H S Q +
      k.factorial * (G.edges \ H.edges).card := by
  let A := (TestSystem.domain S Q).filter fun x => x ∈ G.toPalette.tuples
  let B := (TestSystem.domain S Q).filter fun x => x ∈ H.toPalette.tuples
  have hsub : A ⊆ B ∪ (G.toPalette.tuples \ H.toPalette.tuples) := by
    intro x hx
    obtain ⟨hxd, hxg⟩ := Finset.mem_filter.mp hx
    by_cases hxh : x ∈ H.toPalette.tuples
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxd, hxh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxg, hxh⟩)
  have hcard : (G.toPalette.tuples \ H.toPalette.tuples).card =
      k.factorial * (G.edges \ H.edges).card := by
    rw [← edgeDifference_toPalette, card_toPalette]
    rfl
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le B _).trans_eq (congrArg (B.card + ·) hcard))

/-- Deletion budgets transfer directly to all coordinate tests, without a
regularity or representation assumption. -/
theorem TestDense.of_edge_deletions {G H : KGraph k V} {S : TestSystem k}
    {d η ε : ℝ} (hG : G.TestDense S d η)
    (hedit : ((G.edges \ H.edges).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ k) :
    H.TestDense S d (η + (k.factorial : ℝ) * ε) := by
  intro Q
  have hmain := hG Q
  have hcount : (TestSystem.edgeCount G S Q : ℝ) ≤ TestSystem.edgeCount H S Q +
      (k.factorial : ℝ) * (G.edges \ H.edges).card := by
    exact_mod_cast test_edgeCount_le_add_deletions G H S Q
  have hcost := mul_le_mul_of_nonneg_left hedit (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)
  nlinarith

end SingletonTransfer.KGraph
