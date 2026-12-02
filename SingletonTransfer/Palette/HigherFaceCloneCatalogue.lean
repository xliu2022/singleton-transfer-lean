module

public import SingletonTransfer.Palette.BoundedFaceCatalogue
public import SingletonTransfer.Constructions.CloneConstraintFaces
public import SingletonTransfer.Constructions.FiniteEdgeFamilyInput

/-! # The actual clone cores and linear prescribed tuples used by the face catalogue -/

@[expose] public section

namespace SingletonTransfer.FaceCatalogue

universe u

variable {m : ℕ}

abbrev CloneVertex (A : FiniteEdgeFamily (m + 3)) (q : ℕ) :=
  Fin A.order × Fin (LinearChromatic.witnessOrder (m + 2) (q.choose 2))

def cloneCore (A : FiniteEdgeFamily (m + 3)) (q : ℕ) (i : Fin A.size) :
    KGraph (m + 3) (CloneVertex A q) :=
  (A.graph i).blowup (LinearChromatic.witnessOrder (m + 2) (q.choose 2))

def cloneFaces (A : FiniteEdgeFamily (m + 3)) (q : ℕ) (hc : 1 ≤ q.choose 2)
    (_i : Fin A.size) : Finset (Face (m + 2) (CloneVertex A q)) :=
  KGraph.cloneConstraintFaces (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc)

theorem cloneCore_has_edge (A : FiniteEdgeFamily (m + 3)) (q : ℕ) (i : Fin A.size) :
    (cloneCore A q i).edges.Nonempty := by
  obtain ⟨e, he⟩ := A.has_edge i
  exact ⟨_, ((A.graph i).blowupSection ⟨0, LinearChromatic.witnessOrder_pos _ _⟩).map_edge e he⟩

theorem cloneFaces_linear (A : FiniteEdgeFamily (m + 3)) (q : ℕ) (hc : 1 ≤ q.choose 2)
    (i : Fin A.size) :
    ∀ Y ∈ cloneFaces A q hc i, ∀ Z ∈ cloneFaces A q hc i,
      Y ≠ Z → (Y.val ∩ Z.val).card ≤ 1 :=
  KGraph.cloneConstraintFaces_linear (V := Fin A.order)
    (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc)
    (fun e he f hf hef => LinearChromatic.effectiveGraph_linear
      (m + 2) (q.choose 2) (by omega) hc e f he hf hef)

theorem cloneCore_meets_faces (A : FiniteEdgeFamily (m + 3)) (q : ℕ) (hc : 1 ≤ q.choose 2)
    (i : Fin A.size) :
    ∀ e ∈ (cloneCore A q i).edges, ∀ Y ∈ cloneFaces A q hc i, (e ∩ Y.val).card ≤ 1 :=
  KGraph.blowup_edge_meets_cloneConstraintFaces (A.graph i)
    (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc)

theorem exists_repeated_ordinal (I : Type u) [Fintype I] [Nonempty I] :
    ∃ t : ℕ, 2 ≤ t ∧ ∃ σ : Fin t → I, Function.Surjective σ := by
  classical
  let e := Fintype.equivFin (Fin 2 × I)
  refine ⟨Fintype.card (Fin 2 × I), ?_, fun j => (e.symm j).2, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    have hI : 0 < Fintype.card I := Fintype.card_pos
    omega
  · intro i
    exact ⟨e (0, i), by simp⟩

end SingletonTransfer.FaceCatalogue
