module

public import SingletonTransfer.Structure.NearCompleteSeedHom

/-!
# An actual list of arbitrarily many distinct near-complete triple systems

The choice `L = t + 1000` gives one common vertex order large enough for the
uniform-weight optimization theorem.  Every graph is the complement of an
explicit three-regular graph, and different list entries admit no homomorphism.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.NearCompleteSeeds

open KGraph Palette NearComplete

def chosenLength (t : ℕ) : ℕ := t + 1000

def chosenOrder (t : ℕ) : ℕ := 28 * chosenLength t

theorem chosenOrder_ge (t : ℕ) : 1000 ≤ chosenOrder t := by
  unfold chosenOrder chosenLength
  omega

def missingFamily (t : ℕ) (i : Fin t) : KGraph 3 (Fin (chosenOrder t)) :=
  missing (chosenLength t) i.val (by unfold chosenLength; omega)

def graphFamily (t : ℕ) (i : Fin t) : KGraph 3 (Fin (chosenOrder t)) :=
  tripleComplement (missingFamily t i)

theorem missingFamily_vertexDegree (t : ℕ) (i : Fin t) (x : Fin (chosenOrder t)) :
    (missingFamily t i).vertexDegree x = 3 := missing_vertexDegree _ _ _ x

theorem missingFamily_edges_card (t : ℕ) (i : Fin t) :
    (missingFamily t i).edges.card = chosenOrder t := missing_edges_card _ _ _

theorem graphFamily_edges_card (t : ℕ) (i : Fin t) :
    (graphFamily t i).edges.card = (chosenOrder t).choose 3 - chosenOrder t :=
  graph_edges_card _ _ _

theorem graphFamily_pairCovered (t : ℕ) (i : Fin t) :
    PairCoveredOn (graphFamily t i).toPalette Finset.univ :=
  graph_pairCovered _ _ _ (by unfold chosenLength; omega)

theorem graphFamily_edges_nonempty (t : ℕ) (i : Fin t) :
    (graphFamily t i).edges.Nonempty :=
  graph_edges_nonempty _ _ _ (by unfold chosenLength; omega)

theorem graphFamily_not_hom (t : ℕ) (i j : Fin t) (hij : i ≠ j) :
    ¬ Nonempty (KGraph.Hom (graphFamily t i) (graphFamily t j)) :=
  not_nonempty_hom _ _ _ _ _ (by unfold chosenLength; omega)
    (fun h => hij (Fin.ext h))

theorem graphFamily_injective (t : ℕ) : Function.Injective (graphFamily t) := by
  intro i j hij
  by_contra hne
  apply graphFamily_not_hom t i j hne
  rw [hij]
  exact ⟨KGraph.Hom.refl _⟩

end SingletonTransfer.Structure.NearCompleteSeeds
