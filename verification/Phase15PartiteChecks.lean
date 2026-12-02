module

public import SingletonTransfer.Regularity.PartiteSupport

@[expose] public section

open SingletonTransfer SingletonTransfer.Regularity

namespace Phase15PartiteChecks

def fullSingletonGraph : KGraph 1 (Sigma fun _ : Fin 2 => Fin 2) where
  edges := Finset.univ.powersetCard 1
  uniform := fun _ he => (Finset.mem_powersetCard.mp he).2

def sameClusterPair : Finset (Sigma fun _ : Fin 2 => Fin 2) :=
  {⟨0, 0⟩, ⟨0, 1⟩}

-- Every lower edge is crossing, but r=1 does not force its larger cliques to cross.
example : ∀ E ∈ fullSingletonGraph.edges, Crossing E := by
  intro E hE
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (fullSingletonGraph.uniform E hE)
  intro x hx y hy _
  exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

example : fullSingletonGraph.IsClique sameClusterPair := by
  intro F _ hF
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF⟩

example : ¬ Crossing sameClusterPair := by
  intro h
  have he := h (x₁ := ⟨0, 0⟩) (by simp [sameClusterPair])
    (x₂ := ⟨0, 1⟩) (by simp [sameClusterPair]) rfl
  exact (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun z : Sigma fun _ : Fin 2 => Fin 2 => z.snd) he)

-- The empty cluster set has one crossing assignment, even with empty clusters.
example : Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 0) ∅) = 1 := by
  simp [LocalVertices]

example (a : LocalVertices (fun _ : Fin 2 => Fin 0) ∅) :
    LocalVertices.toEdge a = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [LocalVertices.card_toEdge]
  rfl

-- A nonempty selected cluster with no vertices has no local assignments.
example : Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 0) {0}) = 0 := by
  simp [LocalVertices]

-- Different cluster sizes are retained in the assignment count.
def sizes (i : Fin 3) : ℕ := i.val + 1

example : Fintype.card (LocalVertices (fun i : Fin 3 => Fin (sizes i)) Finset.univ) = 6 := by
  simp only [LocalVertices, Fintype.card_pi, Fintype.card_fin]
  change (∏ i : (Finset.univ : Finset (Fin 3)), sizes i.val) = 6
  rw [Finset.prod_coe_sort]
  decide

end Phase15PartiteChecks

