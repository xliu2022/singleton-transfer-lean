module

public import SingletonTransfer.Constructions.EffectiveMixedTree
public import SingletonTransfer.Density.MixedTreeDensity
public import SingletonTransfer.Density.TestFamilyTransport

/-!
# Effective simultaneous rational transformation by a finite forbidden family

The same recursively constructed finite family works for every admissible
coordinate-test system. Its genuine join obstruction iterates at the same
time, retaining every mixed choice of child and root types.
-/

@[expose] public section

namespace SingletonTransfer.MixedTree

open KGraph TestDensity

universe u v

variable {s : ℕ}

theorem density_step (F : FiniteEdgeFamily (s + 1)) (hs : 2 ≤ s)
    (S : TestSystem (s + 1)) (hS : (S.biUnion id).card = s) :
    density (step F (by omega)).graph S = psi 1 (density F.graph S) := by
  let hs₀ : 0 < s := by omega
  let R := effectiveRelation s F.order hs₀ F.order_pos
  let A := graph R F.graph (blockEquiv s F.order)
  let ei := encodedEquivFin (StepIndex F hs₀)
  let ev := encodedEquivFin (StepVertex F hs₀)
  have hlabel := density_relabel_source_eq
    (fun i : Fin (Fintype.card (StepIndex F hs₀)) => A (ei.symm i)) (fun _ => ev) S
  have hindex := density_reindex_eq A ei.symm ei.symm.surjective S
  have htree := density_graphFamily_eq_psi_one R F.graph (blockEquiv s F.order)
    hs (blockCount_pos s F.order) (effectiveRelation_spec s F.order hs₀ F.order_pos)
    F.has_edge S hS
  exact hlabel.trans (hindex.trans htree)

theorem no_joinPartition_step {ι : Type u} {C : ι → Type v}
    (Base : ∀ i, KGraph (s + 1) (C i))
    (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s) {q : ℕ}
    (hF : ∀ i, ¬ Nonempty (JoinPartition Base (F.graph i) (Fin q))) :
    ∀ i, ¬ Nonempty (JoinPartition Base ((step F hs).graph i) (Fin (q + 1))) := by
  intro i hP
  obtain ⟨P⟩ := hP
  let R := effectiveRelation s F.order hs F.order_pos
  let σ := (encodedEquivFin (StepIndex F hs)).symm i
  have hout := no_joinPartition_succ R F.graph (blockEquiv s F.order) σ Base
    (effectiveRelation_spec s F.order hs F.order_pos) hF
  exact hout ⟨P.comap ((graph R F.graph (blockEquiv s F.order) σ).relabelEmbedding
    (encodedEquivFin (StepVertex F hs)))⟩

theorem density_iterate (F : FiniteEdgeFamily (s + 1)) (hs : 2 ≤ s) (q : ℕ)
    (S : TestSystem (s + 1)) (hS : (S.biUnion id).card = s) :
    density (iterate F (by omega) q).graph S = psi q (density F.graph S) := by
  induction q with
  | zero => simp [iterate]
  | succ q ih =>
    change density (step (iterate F (by omega) q) (by omega)).graph S = _
    rw [density_step _ hs S hS, ih, ← psi_succ q (density_le_one F.has_edge S)]

theorem no_joinPartition_iterate_of_base {ι : Type u} {C : ι → Type v}
    (Base : ∀ i, KGraph (s + 1) (C i))
    (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s)
    (hF : ∀ i, ¬ Nonempty (JoinPartition Base (F.graph i) (Fin 0))) (q : ℕ) :
    ∀ i, ¬ Nonempty (JoinPartition Base ((iterate F hs q).graph i) (Fin q)) := by
  induction q with
  | zero => exact hF
  | succ q ih => exact no_joinPartition_step Base (iterate F hs q) hs ih

theorem no_joinPartition_iterate (F : FiniteEdgeFamily (s + 1)) (hs : 0 < s) (q : ℕ) :
    ∀ i, ¬ Nonempty (JoinPartition F.graph ((iterate F hs q).graph i) (Fin q)) := by
  apply no_joinPartition_iterate_of_base F.graph F hs
  intro i hP
  obtain ⟨P⟩ := hP
  exact P.impossible_with_empty_colors (Embedding.refl (F.graph i))

/-- Complete finite-family rational transformation, with one effective
output family preceding all test systems. -/
theorem iterate_properties (F : FiniteEdgeFamily (s + 1)) (hs : 2 ≤ s) (q : ℕ) :
    (∀ S : TestSystem (s + 1), (S.biUnion id).card = s →
      density (iterate F (by omega) q).graph S = psi q (density F.graph S)) ∧
    (∀ i : Fin (iterate F (by omega) q).size, ¬ Nonempty
      (JoinPartition F.graph ((iterate F (by omega) q).graph i) (Fin q))) :=
  ⟨fun S hS => density_iterate F hs q S hS,
    no_joinPartition_iterate F (by omega) q⟩

end SingletonTransfer.MixedTree
