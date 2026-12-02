module

public import SingletonTransfer.Cherry.K5PairSystem

/-! Restricting actual incidence systems to an injective set of indices. -/

@[expose] public section

namespace SingletonTransfer.Cherry.PairSystem

universe u v w
variable {I : Type u} {J : Type w} {X : Type v}

def reindex (A : PairSystem I X) (f : J → I) : PairSystem J X where
  Edge i j k := A.Edge (f i) (f j) (f k)
  swap i j k := A.swap (f i) (f j) (f k)
  cycle i j k := A.cycle (f i) (f j) (f k)

def reindexColour (colour : Colouring I X) (f : J → I) : Colouring J X :=
  fun i j => colour (f i) (f j)

def FiveWitness.mapIndex {A : PairSystem I X} (f : J ↪ I)
    (w : (A.reindex f).FiveWitness) : A.FiveWitness where
  index := w.index.trans f
  colour := w.colour
  edge := w.edge

theorem FreeFive.reindex {A : PairSystem I X} (h : A.FreeFive) (f : J ↪ I) :
    (A.reindex f).FreeFive := fun ⟨w⟩ => h ⟨w.mapIndex f⟩

theorem SymmetricColouring.reindex {colour : Colouring I X}
    (h : SymmetricColouring colour) (f : J → I) :
    SymmetricColouring (reindexColour colour f) :=
  fun i j x => h (f i) (f j) x

variable [Fintype X]

theorem Bicoloured.reindex {A : PairSystem I X} {μ : X → ℝ}
    {colour : Colouring I X} (h : A.Bicoloured μ colour) (f : J ↪ I) :
    (A.reindex f).Bicoloured μ (reindexColour colour f) := by
  refine ⟨h.1.reindex f, ?_, ?_⟩
  · intro i j hij c
    exact h.2.1 (f i) (f j) (f.injective.ne hij) c
  · intro i j k hij hik hjk a b c he
    exact h.2.2 (f i) (f j) (f k)
      (f.injective.ne hij) (f.injective.ne hik) (f.injective.ne hjk) a b c he

theorem CompletionDense.reindex {A : PairSystem I X} {μ : X → ℝ} {d : ℝ}
    (h : A.CompletionDense μ d) (f : J ↪ I) :
    (A.reindex f).CompletionDense μ d := by
  intro i j k hij hik hjk a b
  exact h (f i) (f j) (f k)
    (f.injective.ne hij) (f.injective.ne hik) (f.injective.ne hjk) a b

theorem MonochromaticCompletionDense.reindex {A : PairSystem I X} {μ : X → ℝ}
    {colour : Colouring I X} {d : ℝ}
    (h : A.MonochromaticCompletionDense μ colour d) (f : J ↪ I) :
    (A.reindex f).MonochromaticCompletionDense μ (reindexColour colour f) d := by
  intro i j k hij hik hjk a b hab
  exact h (f i) (f j) (f k)
    (f.injective.ne hij) (f.injective.ne hik) (f.injective.ne hjk) a b hab

end SingletonTransfer.Cherry.PairSystem
