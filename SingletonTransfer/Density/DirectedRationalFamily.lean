module

public import SingletonTransfer.Density.DirectedNormalization
public import SingletonTransfer.Density.DirectedJoinCapacity

/-! The full directed rational family transformation for arbitrary finite input
orders, preserving the literal original forbidden family at the join-class boundary. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open Palette DirectedDensity

namespace DirectedTree

universe u v

theorem no_joinPartition_iterate_of_embeddings {ι : Type u} {C : ι → Type v}
    (Base : ∀ i, Palette 3 (C i)) (F : FiniteDirectedFamily)
    (hF : ∀ j, ∃ i, Nonempty (Embedding (Base i) (F.relation j))) (q : ℕ) :
    ∀ j, ¬ Nonempty (JoinPartition Base ((iterate F q).relation j) (Fin q)) := by
  induction q with
  | zero =>
    intro j hP
    obtain ⟨P⟩ := hP
    obtain ⟨i,⟨e⟩⟩ := hF j
    exact P.impossible_with_empty_colors e
  | succ q ih => exact no_joinPartition_step Base (iterate F q) ih

end DirectedTree

namespace DirectedNormalization

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι]
  {C : ι → Type v} [∀ i, Fintype (C i)]

def transformedFamily (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) (q : ℕ) :
    FiniteDirectedFamily := DirectedTree.iterate (normalize F hR hF) q

theorem transformedFamily_specification (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) (q : ℕ) :
    density (transformedFamily F hR hF q).relation = psi q (density F) ∧
      ∀ j, ¬ Nonempty (JoinPartition F ((transformedFamily F hR hF q).relation j) (Fin q)) := by
  constructor
  · rw [transformedFamily,DirectedTree.density_iterate,density_normalize]
  · exact DirectedTree.no_joinPartition_iterate_of_embeddings F (normalize F hR hF)
      (exists_original_embedding F hR hF) q

theorem directed_join_capacity_eq_psi (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) (q : ℕ) :
    DirectedJoinDensity.capacity F q = psi q (density F) := by
  obtain ⟨hden,hout⟩ := transformedFamily_specification F hR hF q
  apply le_antisymm
  · rw [← hden]
    exact DirectedJoinDensity.capacity_le_density_of_outside F hF
      (transformedFamily F hR hF q).relation q hout
  · exact DirectedJoinDensity.psi_le_capacity F hF q

end DirectedNormalization
end SingletonTransfer
