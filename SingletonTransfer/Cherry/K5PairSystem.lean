module

public import SingletonTransfer.Cherry.K5Averaging
public import SingletonTransfer.Cherry.K5Bicolouring

/-!
# Symmetric pair incidence systems

The three arguments after the indices belong to the pairs `ij`, `ik`, and
`jk`, respectively.  A common finite alphabet avoids dependent casts while
retaining the incidence of all three actual pair classes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

open WeightedKernel K5Averaging

universe u v

structure PairSystem (I : Type u) (X : Type v) where
  Edge : I → I → I → X → X → X → Prop
  swap : ∀ i j k a b c, Edge i j k a b c ↔ Edge j i k a c b
  cycle : ∀ i j k a b c, Edge i j k a b c ↔ Edge j k i c a b

namespace PairSystem

variable {I : Type u} {X : Type v}

theorem reverse (A : PairSystem I X) (i j k : I) (a b c : X) :
    A.Edge i j k a b c ↔ A.Edge k j i c b a := by
  exact (A.cycle i j k a b c).trans (A.swap j k i c a b)

theorem swap_last (A : PairSystem I X) (i j k : I) (a b c : X) :
    A.Edge i j k a b c ↔ A.Edge i k j b a c := by
  exact (A.swap i j k a b c).trans (A.cycle j i k a c b)

abbrev Colouring (I : Type u) (X : Type v) := I → I → X → Bool

def SymmetricColouring (colour : Colouring I X) : Prop :=
  ∀ i j x, colour i j x = colour j i x

def Bicoloured [Fintype X] (A : PairSystem I X) (μ : X → ℝ)
    (colour : Colouring I X) : Prop :=
  SymmetricColouring colour ∧
    (∀ i j, i ≠ j → ∀ c, 0 < event μ (fun x => colour i j x = c)) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c,
      A.Edge i j k a b c →
      ¬ (colour i j a = colour i k b ∧ colour i k b = colour j k c)

def CompletionDense [Fintype X] (A : PairSystem I X) (μ : X → ℝ) (d : ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b,
    d ≤ event μ (fun c => A.Edge i j k a b c)

def MonochromaticCompletionDense [Fintype X] (A : PairSystem I X)
    (μ : X → ℝ) (colour : Colouring I X) (d : ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b,
    colour i j a = colour i k b →
    d ≤ event μ (fun c => A.Edge i j k a b c)

theorem CompletionDense.monochromatic [Fintype X] {A : PairSystem I X}
    {μ : X → ℝ} {d : ℝ} (h : A.CompletionDense μ d) (colour : Colouring I X) :
    A.MonochromaticCompletionDense μ colour d :=
  fun i j k hij hik hjk a b _ => h i j k hij hik hjk a b

theorem CompletionDense.mono [Fintype X] {A : PairSystem I X}
    {μ : X → ℝ} {d d' : ℝ} (h : A.CompletionDense μ d) (hdd : d' ≤ d) :
    A.CompletionDense μ d' :=
  fun i j k hij hik hjk a b => hdd.trans (h i j k hij hik hjk a b)

theorem MonochromaticCompletionDense.mono [Fintype X] {A : PairSystem I X}
    {μ : X → ℝ} {colour : Colouring I X} {d d' : ℝ}
    (h : A.MonochromaticCompletionDense μ colour d) (hdd : d' ≤ d) :
    A.MonochromaticCompletionDense μ colour d' :=
  fun i j k hij hik hjk a b hab => hdd.trans (h i j k hij hik hjk a b hab)

/-- Ten compatible constituent edges on five distinct indices. -/
structure FiveWitness (A : PairSystem I X) where
  index : Fin 5 ↪ I
  colour : Fin 5 → Fin 5 → X
  edge : ∀ i j k : Fin 5, i < j → j < k →
    A.Edge (index i) (index j) (index k) (colour i j) (colour i k) (colour j k)

def FreeFive (A : PairSystem I X) : Prop := ¬ Nonempty A.FiveWitness

theorem fiveWitness_of_ten_edges (A : PairSystem I X) (f : Fin 5 ↪ I)
    (x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : X)
    (h012 : A.Edge (f 0) (f 1) (f 2) x01 x02 x12)
    (h013 : A.Edge (f 0) (f 1) (f 3) x01 x03 x13)
    (h014 : A.Edge (f 0) (f 1) (f 4) x01 x04 x14)
    (h023 : A.Edge (f 0) (f 2) (f 3) x02 x03 x23)
    (h024 : A.Edge (f 0) (f 2) (f 4) x02 x04 x24)
    (h034 : A.Edge (f 0) (f 3) (f 4) x03 x04 x34)
    (h123 : A.Edge (f 1) (f 2) (f 3) x12 x13 x23)
    (h124 : A.Edge (f 1) (f 2) (f 4) x12 x14 x24)
    (h134 : A.Edge (f 1) (f 3) (f 4) x13 x14 x34)
    (h234 : A.Edge (f 2) (f 3) (f 4) x23 x24 x34) :
    Nonempty A.FiveWitness := by
  let χ : Fin 5 → Fin 5 → X :=
    ![![x01,x01,x02,x03,x04], ![x01,x01,x12,x13,x14],
      ![x02,x12,x01,x23,x24], ![x03,x13,x23,x01,x34],
      ![x04,x14,x24,x34,x01]]
  refine ⟨⟨f, χ, ?_⟩⟩
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals fin_cases k <;> norm_num at hjk
  all_goals assumption

end PairSystem
end SingletonTransfer.Cherry
