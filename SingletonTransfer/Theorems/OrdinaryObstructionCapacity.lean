module

public import SingletonTransfer.Theorems.OrdinaryObstruction
public import SingletonTransfer.Hypergraph.EdgeDensity

/-!
# Capacity of the actual ordinary obstruction

The finite ordinary obstruction has an edge. Among symmetric rainbow finite
palettes, its homomorphism-free class has exactly the capacity of the original
root-deletion class. Both inequalities follow from the actual graph mapping
properties of the constructed obstruction.
-/

@[expose] public section

namespace SingletonTransfer.Palette.GuardedCatalogue

universe u v w

variable {k h q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The ordinary obstruction has an actual unordered edge. -/
theorem ordinaryGraph_edges_nonempty (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q) :
    (ordinaryGraph A hAedge hA hsize hk hq).edges.Nonempty := by
  classical
  by_contra hnonempty
  have hempty : (ordinaryGraph A hAedge hA hsize hk hq).edges = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hnonempty
  have hp : (KGraph.empty k Unit).toPalette = empty k Unit := by
    apply congrArg Palette.mk
    ext t
    simp [KGraph.empty]
  have hroot : RootClass A q (KGraph.empty k Unit).toPalette := by
    rw [hp]
    exact (deficient_empty A hAedge).rootClass q
  apply ordinaryGraph_not_hom_to_rootClass A hAedge hA hsize hk hh hq
    (KGraph.empty k Unit) hroot
  refine ⟨{ toFun := fun _ => (), map_edge := ?_ }⟩
  intro e he
  simp only [hempty, Finset.notMem_empty] at he

/-- The full palette of the actual obstruction contains an ordering of an edge. -/
theorem ordinaryGraph_tuples_nonempty (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q) :
    (ordinaryGraph A hAedge hA hsize hk hq).toPalette.tuples.Nonempty := by
  obtain ⟨e, he⟩ := ordinaryGraph_edges_nonempty A hAedge hA hsize hk hh hq
  obtain ⟨t, ht, _⟩ :=
    ((ordinaryGraph A hAedge hA hsize hk hq).mem_edges_iff e).mp he
  exact ⟨t, ht⟩

/-- A symmetric rainbow palette avoiding the obstruction has at most the
ordinary root-class capacity. -/
theorem lagrangian_le_capacity_of_ordinaryGraph_homFree
    (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (P : Palette k V)
    (hR : P.Rainbow) (hS : P.Symmetric)
    (hfree : P.HomFree (ordinaryGraph A hAedge hA hsize hk hq).toPalette) :
    lagrangian P ≤ ordinaryRootClassCapacity A q := by
  by_contra hle
  have hDense : ordinaryRootClassCapacity A q < lagrangian (P.toKGraph hR).toPalette := by
    rw [toKGraph_toPalette hR hS]
    exact lt_of_not_ge hle
  obtain ⟨f⟩ := ordinaryGraph_hom_of_capacity_lt A hAedge hA hsize hk hq
    (P.toKGraph hR) hDense
  apply hfree
  have hhom := f.toPalette
  rw [toKGraph_toPalette hR hS] at hhom
  exact ⟨hhom⟩

/-- Every ordinary member of the root-deletion class avoids the actual obstruction. -/
theorem ordinaryGraph_homFree_of_rootClass (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (P : Palette k V)
    (hRoot : RootClass A q P) (hR : P.Rainbow) (hS : P.Symmetric) :
    P.HomFree (ordinaryGraph A hAedge hA hsize hk hq).toPalette := by
  intro hhom
  have hRoot' : RootClass A q (P.toKGraph hR).toPalette := by
    rwa [toKGraph_toPalette hR hS]
  apply ordinaryGraph_not_hom_to_rootClass A hAedge hA hsize hk hh hq
    (P.toKGraph hR) hRoot'
  apply (KGraph.hom_toPalette_iff _ _).mp
  simpa only [toKGraph_toPalette hR hS] using hhom

/-- Forbidding the constructed single graph has exactly the ordinary
root-deletion capacity of the original family. -/
theorem ordinaryGraph_ordinaryDeficientCapacity_eq (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q) :
    ordinaryDeficientCapacity
      (fun _ : Unit => (ordinaryGraph A hAedge hA hsize hk hq).toPalette) =
      ordinaryRootClassCapacity A q := by
  apply le_antisymm
  · apply FinitePalette.capacity_le (ordinaryDeficientModels_nonempty _
      (fun _ => ordinaryGraph_tuples_nonempty A hAedge hA hsize hk hh hq))
    rintro P ⟨hfree, hR, hS⟩
    exact lagrangian_le_capacity_of_ordinaryGraph_homFree A hAedge hA hsize hk hq
      P.palette hR hS (hfree ())
  · apply FinitePalette.capacity_le (ordinaryRootModels_nonempty A q hAedge)
    rintro P ⟨hRoot, hR, hS⟩
    apply lagrangian_le_ordinaryDeficientCapacity _ hR hS
    intro _
    exact ordinaryGraph_homFree_of_rootClass A hAedge hA hsize hk hh hq
      P.palette hRoot hR hS

end SingletonTransfer.Palette.GuardedCatalogue
