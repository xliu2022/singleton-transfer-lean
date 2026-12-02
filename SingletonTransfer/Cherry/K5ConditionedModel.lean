module

public import SingletonTransfer.Cherry.K5PairConditioning
public import SingletonTransfer.Cherry.K5BicolouredModel

/-! Reading a bicoloured incidence system as ten actual conditioned relations. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open K5Averaging Palette WeightedKernel

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

def bluePair : Fin 5 → Fin 5 × Fin 5 := ![(0,1),(1,2),(2,3),(3,4),(0,4)]
def redPair : Fin 5 → Fin 5 × Fin 5 := ![(0,2),(1,3),(2,4),(0,3),(1,4)]

theorem bluePair_ne (i : Fin 5) : (bluePair i).1 ≠ (bluePair i).2 := by
  fin_cases i <;> decide

theorem redPair_ne (i : Fin 5) : (redPair i).1 ≠ (redPair i).2 := by
  fin_cases i <;> decide

abbrev BluePoints (colour : Colouring I X) (f : Fin 5 ↪ I) (c : Bool) (i : Fin 5) : Type v :=
  ColourPoints (colour (f (bluePair i).1) (f (bluePair i).2)) c

abbrev RedPoints (colour : Colouring I X) (f : Fin 5 ↪ I) (c : Bool) (i : Fin 5) : Type v :=
  ColourPoints (colour (f (redPair i).1) (f (redPair i).2)) (!c)

def conditionedModel (A : PairSystem I X) (μ : X → ℝ)
    (hμ : IsProbabilityWeight μ) (colour : Colouring I X)
    (hcolour : A.Bicoloured μ colour) (f : Fin 5 ↪ I) (c : Bool) :
    BicolouredFiveModel (BluePoints colour f c) (RedPoints colour f c) where
  blueWeight i := colourLaw μ (colour (f (bluePair i).1) (f (bluePair i).2)) c
  redWeight i := colourLaw μ (colour (f (redPair i).1) (f (redPair i).2)) (!c)
  blueProbability i := colourLaw_probability hμ.1 _ _
    (hcolour.2.1 _ _ (f.injective.ne (bluePair_ne i)) c)
  redProbability i := colourLaw_probability hμ.1 _ _
    (hcolour.2.1 _ _ (f.injective.ne (redPair_ne i)) (!c))
  edge123 x y z := A.Edge (f 0) (f 1) (f 2) x.val y.val z.val
  edge124 x y z := A.Edge (f 0) (f 1) (f 3) x.val y.val z.val
  edge125 x y z := A.Edge (f 0) (f 1) (f 4) x.val y.val z.val
  edge134 x y z := A.Edge (f 0) (f 2) (f 3) x.val y.val z.val
  edge135 x y z := A.Edge (f 0) (f 2) (f 4) x.val y.val z.val
  edge145 x y z := A.Edge (f 0) (f 3) (f 4) x.val y.val z.val
  edge234 x y z := A.Edge (f 1) (f 2) (f 3) x.val y.val z.val
  edge235 x y z := A.Edge (f 1) (f 2) (f 4) x.val y.val z.val
  edge245 x y z := A.Edge (f 1) (f 3) (f 4) x.val y.val z.val
  edge345 x y z := A.Edge (f 2) (f 3) (f 4) x.val y.val z.val

theorem conditionedModel_degrees (A : PairSystem I X) (μ : X → ℝ)
    (hμ : IsProbabilityWeight μ) (colour : Colouring I X)
    (hcolour : A.Bicoloured μ colour) (f : Fin 5 ↪ I) (c : Bool)
    {d blue red : ℝ} (hd : 0 ≤ d)
    (hdegree : A.MonochromaticCompletionDense μ colour d)
    (hblue : ∀ i j : Fin 5, i ≠ j → event μ (fun x => colour (f i) (f j) x = c) ≤ blue)
    (hred : ∀ i j : Fin 5, i ≠ j → event μ (fun x => colour (f i) (f j) x = !c) ≤ red) :
    (A.conditionedModel μ hμ colour hcolour f c).Degrees (d/blue) (d/red) := by
  have hc : c ≠ !c := by cases c <;> decide
  have hn (i j : Fin 5) (h : i ≠ j) : f i ≠ f j := f.injective.ne h
  constructor
  · intro x z
    exact conditioned_edge_middle hcolour hdegree hd
      (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 1 2 (by decide)) hc
      (colourPoints_value x) (colourPoints_value z) (hred 0 2 (by decide))
  · intro y z
    exact conditioned_edge_first hcolour hdegree hd
      (hn 0 1 (by decide)) (hn 0 3 (by decide)) (hn 1 3 (by decide)) hc.symm
      (colourPoints_value y) (colourPoints_value z) (hblue 0 1 (by decide))
  · intro x y
    exact conditioned_edge_last hcolour hdegree hd
      (hn 0 1 (by decide)) (hn 0 4 (by decide)) (hn 1 4 (by decide)) hc
      (colourPoints_value x) (colourPoints_value y) (hred 1 4 (by decide))
  · intro x y
    exact conditioned_edge_last hcolour hdegree hd
      (hn 0 2 (by decide)) (hn 0 3 (by decide)) (hn 2 3 (by decide)) hc.symm
      (colourPoints_value x) (colourPoints_value y) (hblue 2 3 (by decide))
  · intro x z
    exact conditioned_edge_middle hcolour hdegree hd
      (hn 0 2 (by decide)) (hn 0 4 (by decide)) (hn 2 4 (by decide)) hc.symm
      (colourPoints_value x) (colourPoints_value z) (hblue 0 4 (by decide))
  · intro y z
    exact conditioned_edge_first hcolour hdegree hd
      (hn 0 3 (by decide)) (hn 0 4 (by decide)) (hn 3 4 (by decide)) hc
      (colourPoints_value y) (colourPoints_value z) (hred 0 3 (by decide))
  · intro x z
    exact conditioned_edge_middle hcolour hdegree hd
      (hn 1 2 (by decide)) (hn 1 3 (by decide)) (hn 2 3 (by decide)) hc
      (colourPoints_value x) (colourPoints_value z) (hred 1 3 (by decide))
  · intro y z
    exact conditioned_edge_first hcolour hdegree hd
      (hn 1 2 (by decide)) (hn 1 4 (by decide)) (hn 2 4 (by decide)) hc.symm
      (colourPoints_value y) (colourPoints_value z) (hblue 1 2 (by decide))
  · intro x y
    exact conditioned_edge_last hcolour hdegree hd
      (hn 1 3 (by decide)) (hn 1 4 (by decide)) (hn 3 4 (by decide)) hc.symm
      (colourPoints_value x) (colourPoints_value y) (hblue 3 4 (by decide))
  · intro x z
    exact conditioned_edge_middle hcolour hdegree hd
      (hn 2 3 (by decide)) (hn 2 4 (by decide)) (hn 3 4 (by decide)) hc
      (colourPoints_value x) (colourPoints_value z) (hred 2 4 (by decide))

theorem fiveWitness_of_conditionedModel (A : PairSystem I X) (μ : X → ℝ)
    (hμ : IsProbabilityWeight μ) (colour : Colouring I X)
    (hcolour : A.Bicoloured μ colour) (f : Fin 5 ↪ I) (c : Bool)
    (h : Nonempty (A.conditionedModel μ hμ colour hcolour f c).Witness) :
    Nonempty A.FiveWitness := by
  obtain ⟨w⟩ := h
  exact A.fiveWitness_of_ten_edges f
    w.blue12.val w.red13.val w.red14.val w.blue15.val w.blue23.val
    w.red24.val w.red25.val w.blue34.val w.red35.val w.blue45.val
    w.edge123 w.edge124 w.edge125 w.edge134 w.edge135
    w.edge145 w.edge234 w.edge235 w.edge245 w.edge345

end SingletonTransfer.Cherry.PairSystem
