module

public import SingletonTransfer.Cherry.K5ConditionalAveraging

/-!
# The ten typed relations in the bicoloured five-clique argument

Blue pair classes are 12, 23, 34, 45, 15. Red pair classes are 13, 24,
35, 14, 25. The probability laws may differ at every class.
-/

@[expose] public section

namespace SingletonTransfer.Cherry

open WeightedKernel Palette K5Averaging

universe u v

structure BicolouredFiveModel (B : Fin 5 → Type u) (R : Fin 5 → Type v)
    [∀ i, Fintype (B i)] [∀ i, Fintype (R i)] where
  blueWeight : ∀ i, B i → ℝ
  redWeight : ∀ i, R i → ℝ
  blueProbability : ∀ i, IsProbabilityWeight (blueWeight i)
  redProbability : ∀ i, IsProbabilityWeight (redWeight i)
  edge123 : B 0 → R 0 → B 1 → Prop
  edge124 : B 0 → R 3 → R 1 → Prop
  edge125 : B 0 → B 4 → R 4 → Prop
  edge134 : R 0 → R 3 → B 2 → Prop
  edge135 : R 0 → B 4 → R 2 → Prop
  edge145 : R 3 → B 4 → B 3 → Prop
  edge234 : B 1 → R 1 → B 2 → Prop
  edge235 : B 1 → R 4 → R 2 → Prop
  edge245 : R 1 → R 4 → B 3 → Prop
  edge345 : B 2 → R 2 → B 3 → Prop

namespace BicolouredFiveModel

variable {B : Fin 5 → Type u} {R : Fin 5 → Type v}
  [∀ i, Fintype (B i)] [∀ i, Fintype (R i)]

structure Degrees (S : BicolouredFiveModel B R) (a b : ℝ) : Prop where
  degree123 : ∀ x z, b ≤ event (S.redWeight 0) (fun y => S.edge123 x y z)
  degree124 : ∀ y z, a ≤ event (S.blueWeight 0) (fun x => S.edge124 x y z)
  degree125 : ∀ x y, b ≤ event (S.redWeight 4) (fun z => S.edge125 x y z)
  degree134 : ∀ x y, a ≤ event (S.blueWeight 2) (fun z => S.edge134 x y z)
  degree135 : ∀ x z, a ≤ event (S.blueWeight 4) (fun y => S.edge135 x y z)
  degree145 : ∀ y z, b ≤ event (S.redWeight 3) (fun x => S.edge145 x y z)
  degree234 : ∀ x z, b ≤ event (S.redWeight 1) (fun y => S.edge234 x y z)
  degree235 : ∀ y z, a ≤ event (S.blueWeight 1) (fun x => S.edge235 x y z)
  degree245 : ∀ x y, a ≤ event (S.blueWeight 3) (fun z => S.edge245 x y z)
  degree345 : ∀ x z, b ≤ event (S.redWeight 2) (fun y => S.edge345 x y z)

structure Witness (S : BicolouredFiveModel B R) where
  blue12 : B 0
  blue23 : B 1
  blue34 : B 2
  blue45 : B 3
  blue15 : B 4
  red13 : R 0
  red24 : R 1
  red35 : R 2
  red14 : R 3
  red25 : R 4
  edge123 : S.edge123 blue12 red13 blue23
  edge124 : S.edge124 blue12 red14 red24
  edge125 : S.edge125 blue12 blue15 red25
  edge134 : S.edge134 red13 red14 blue34
  edge135 : S.edge135 red13 blue15 red35
  edge145 : S.edge145 red14 blue15 blue45
  edge234 : S.edge234 blue23 red24 blue34
  edge235 : S.edge235 blue23 red25 red35
  edge245 : S.edge245 red24 red25 blue45
  edge345 : S.edge345 blue34 red35 blue45

end BicolouredFiveModel
end SingletonTransfer.Cherry
