module

public import SingletonTransfer.Constructions.EffectiveDirectedTree
public import SingletonTransfer.Density.DirectedTreeDensity
public import SingletonTransfer.Density.DirectedFamilyTransport

/-! A computable finite directed family with the exact iterated rational density. -/

@[expose] public section

namespace SingletonTransfer.DirectedTree

open Palette DirectedDensity

theorem density_step (F : FiniteDirectedFamily) :
    density (step F).relation = psi 1 (density F.relation) := by
  change density (fun i =>
    (relation F.relation ((MixedTree.encodedEquivFin (StepIndex F)).symm i)).image
      (MixedTree.encodedEquivFin (Vertex F.order))) = _
  rw [density_image _
    (fun i => relation_has_tuple F.relation
      ((MixedTree.encodedEquivFin (StepIndex F)).symm i) F.has_tuple)
    (fun _ => MixedTree.encodedEquivFin (Vertex F.order))]
  rw [density_reindex_surjective _
    (fun σ => relation_has_tuple F.relation σ F.has_tuple) _
    (MixedTree.encodedEquivFin (StepIndex F)).symm.surjective]
  exact density_relation_eq_psi_one F.relation F.has_tuple

theorem density_iterate (F : FiniteDirectedFamily) (q : ℕ) :
    density (iterate F q).relation = psi q (density F.relation) := by
  induction q with
  | zero => simp only [iterate,psi_zero]
  | succ q ih =>
    change density (step (iterate F q)).relation = _
    rw [density_step,ih,← psi_succ q (density_le_one F.has_tuple)]

theorem iterate_specification (F : FiniteDirectedFamily) (q : ℕ) :
    density (iterate F q).relation = psi q (density F.relation) ∧
      ∀ i, ¬ Nonempty (JoinPartition F.relation ((iterate F q).relation i) (Fin q)) :=
  ⟨density_iterate F q,no_joinPartition_iterate F q⟩

end SingletonTransfer.DirectedTree
