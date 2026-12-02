module

public import SingletonTransfer.Reduced.CompletionDegree
public import SingletonTransfer.Hypergraph.CliqueFive

/-! Two colours on each genuine reduced pair class, with monochromatic cherry degrees. -/

@[expose] public section

namespace SingletonTransfer.Cherry

open WeightedKernel

universe u
variable {I : Type u} [LinearOrder I]

abbrev ReducedColouring (R : ReducedGraph 3 I) :=
  ∀ p : Face 2 I, Fin (R.size p) → Bool

def Bicoloured (R : ReducedGraph 3 I) (colour : ReducedColouring R) : Prop :=
  (∀ p c, ∃ v, colour p v = c) ∧
    ∀ e (x : R.Tuple e), x ∈ R.tuples e →
      ¬ ∃ c : Bool, ∀ i : Fin 3,
        colour (KGraph.faceTuple e.val e.property i) (x i) = c

def MonochromaticCompletionDense (R : ReducedGraph 3 I)
    (colour : ReducedColouring R) (d : ℝ) : Prop :=
  ∀ e (i : Fin 3) (x : R.Tuple e),
    (∃ c : Bool, ∀ j : Fin 3, j ≠ i →
      colour (KGraph.faceTuple e.val e.property j) (x j) = c) →
    d ≤ mean (uniformFinWeight (R.size (KGraph.faceTuple e.val e.property i)))
      (fun v => indicator (R.tuples e) (Function.update x i v))

theorem MonochromaticCompletionDense.mono {R : ReducedGraph 3 I}
    {colour : ReducedColouring R} {d d' : ℝ}
    (h : MonochromaticCompletionDense R colour d) (hdd : d' ≤ d) :
    MonochromaticCompletionDense R colour d' :=
  fun e i x hx => hdd.trans (h e i x hx)

theorem monochromaticCompletionDense_of_completionDense
    {R : ReducedGraph 3 I} (colour : ReducedColouring R) {d : ℝ}
    (h : R.CompletionDense d) : MonochromaticCompletionDense R colour d :=
  fun e i x _ => h e i x

end SingletonTransfer.Cherry
