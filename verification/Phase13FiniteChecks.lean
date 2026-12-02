module

public import SingletonTransfer.Reduced.Palette
public import SingletonTransfer.Reduced.Projection
public import SingletonTransfer.Reduced.Restriction
public import SingletonTransfer.Reduced.RoundStep
public import SingletonTransfer.Reduced.SamplingProducts
public meta import SingletonTransfer.Reduced.Palette
public meta import SingletonTransfer.Reduced.Projection
public meta import SingletonTransfer.Reduced.Restriction
public meta import SingletonTransfer.Reduced.RoundStep
public meta import SingletonTransfer.Reduced.SamplingProducts

/-!
Finite checks of reduced-class cardinalities, deletion-coordinate order,
labelled multiplicities, round concatenation, admissible profiles, and round
collisions.  Evaluations are separate from the kernel-checked assertions.
The repeated-sample evaluation uses the executable defining predicate of
`sampledConstituents`; a theorem identifies it with that actual construction.
-/

@[expose] public section

open SingletonTransfer
open SingletonTransfer.ReducedGraph
open SingletonTransfer.Reduced.Rounds

namespace Phase13FiniteChecks

local instance {k : ℕ} (j : ℕ) (ν : Fin k → ℕ) : Decidable (Admissible j ν) := by
  unfold Admissible
  infer_instance

-- 1. Relation counts include the distinct positive-arity and nullary empty-color cases.
#eval (Fintype.card (Finset (Fin 3 → Fin 2)),
  Fintype.card (Finset (Fin 3 → Fin 0)), Fintype.card (Finset (Fin 0 → Fin 0)))

example : Fintype.card (Finset (Fin 3 → Fin 2)) = 256 := by
  rw [ReducedConstituents.palette_color_count]
  norm_num

example : Fintype.card (Finset (Fin 3 → Fin 0)) = 1 := by decide
example : Fintype.card (Finset (Fin 0 → Fin 0)) = 2 := by decide

def triple : Face 3 (Fin 3) := ⟨Finset.univ, by decide⟩

theorem triple_enumeration (i : Fin 3) :
    triple.val.orderEmbOfFin triple.property i = i := by
  have h : (OrderIso.refl (Fin 3)).toOrderEmbedding =
      triple.val.orderEmbOfFin triple.property := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact Finset.mem_univ _
  exact congrArg (fun f : Fin 3 ↪o Fin 3 => f i) h.symm

def heterogeneousSize (X : Face 2 (Fin 3)) : ℕ :=
  if X.val = {1, 2} then 2 else if X.val = {0, 2} then 3 else 4

def heterogeneous : ReducedGraph 3 (Fin 3) where
  size := heterogeneousSize
  size_pos := by
    intro X
    unfold heterogeneousSize
    split <;> (try split) <;> norm_num
  tuples := fun _ => Finset.univ

def faceMask (X : Face 2 (Fin 3)) : ℕ :=
  ∑ v ∈ X.val, 2 ^ v.val

-- 2. Deleting vertices 0,1,2 gives masks 6,5,3 and class sizes 2,3,4.
#eval (List.ofFn (fun i : Fin 3 => faceMask (KGraph.faceTuple triple.val triple.property i)),
  List.ofFn (fun i : Fin 3 => heterogeneous.size
    (KGraph.faceTuple triple.val triple.property i)), Fintype.card (heterogeneous.Tuple triple))

example : List.ofFn (fun i : Fin 3 =>
    faceMask (KGraph.faceTuple triple.val triple.property i)) = [6, 5, 3] := by
  simp only [faceMask, KGraph.faceTuple_val, triple_enumeration]
  decide

example : Fintype.card (heterogeneous.Tuple triple) = 24 := by
  rw [ReducedGraph.tuple_card]
  simp only [heterogeneous, heterogeneousSize, KGraph.faceTuple_val, triple_enumeration]
  decide

example (R : ReducedGraph 3 (Fin 3)) :
    R.size (KGraph.faceTuple triple.val triple.property 0) ≠ 0 :=
  Nat.ne_of_gt (R.size_pos _)

def orderedPattern : Fin 3 → Fin 2 := fun i => if i = 1 then 1 else 0

def asymmetricPalette : Palette 3 (Fin 2) := ⟨{orderedPattern}⟩

def original : ReducedGraph 3 (Fin 3) := ofPalette asymmetricPalette (by decide)

def repeatedSample (_X : Face 2 (Fin 3)) (j : Fin 3) : Fin 2 :=
  if j = 2 then 1 else 0

def originalSample (X : Face 2 (Fin 3)) : Fin 3 → Fin (original.size X) :=
  repeatedSample X

def repeatedImage (a : Fin 3 → Fin 3) : Fin 3 → Fin 2 :=
  fun i => if a i = 2 then 1 else 0

def acceptedPositions : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun a => repeatedImage a ∈ asymmetricPalette.tuples

theorem sampled_positions_eq :
    (original.sampledConstituents originalSample triple).tuples = acceptedPositions := by
  ext a
  rw [mem_sampledConstituents]
  simp only [acceptedPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

-- 3. Four labelled tuples map to one original edge: densities are 4/27 and 1/8.
#eval (acceptedPositions.card, (acceptedPositions.image repeatedImage).card,
  Fintype.card (Fin 3 → Fin 3), (asymmetricPalette.tuples.card : ℚ) / 8,
  (acceptedPositions.card : ℚ) / 27)

example : (original.sampledConstituents originalSample triple).tuples.card = 4 := by
  rw [sampled_positions_eq]
  decide

example : (acceptedPositions.image repeatedImage).card = 1 := by decide

def roundSamples (j : Fin 2) (a : Fin 3) : ℕ := 10 * j.val + a.val

def concatenationCode (a : Fin (2 * 3)) : ℕ :=
  roundSamples (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

-- 4. Round-major concatenation retains the order of every within-round label.
#eval List.ofFn concatenationCode

example : Reduced.Sampling.concatenate roundSamples = concatenationCode := rfl

example : List.ofFn (Reduced.Sampling.concatenate roundSamples) =
    [0, 1, 2, 10, 11, 12] := by decide

def admissibleProfile (i : Fin 4) : ℕ :=
  if i = 2 then 2 else if i = 3 then 3 else 0

def repeatedProfile (i : Fin 4) : ℕ := if i = 1 ∨ i = 2 then 2 else 0

-- 5. Repeated zero is allowed, repeated positive labels and future labels are not.
#eval ([decide (Admissible 3 admissibleProfile), decide (Admissible 3 repeatedProfile),
    decide (Admissible 3 (Function.update admissibleProfile 3 4)),
    decide (Admissible 0 (0 : Fin 4 → ℕ))],
  [positiveCount admissibleProfile, positiveCount (Function.update admissibleProfile 2 0),
    positiveCount (0 : Fin 4 → ℕ)])

example : Admissible 3 admissibleProfile := by decide
example : ¬ Admissible 3 repeatedProfile := by decide
example : ¬ Admissible 3 (Function.update admissibleProfile 3 4) := by decide

example : positiveCount admissibleProfile =
    positiveCount (Function.update admissibleProfile 2 0) + 1 :=
  positiveCount_update_zero admissibleProfile 2 (by decide)

def distinctRounds (i : Fin 3) : Fin 4 := if i = 2 then 3 else i.castSucc

def repeatedRounds (i : Fin 3) : Fin 4 := if i = 0 then 0 else 1

-- 6. Adding one to round labels makes all coordinates sampled; injectivity is separate.
#eval (List.ofFn (fun i => (distinctRounds i).val + 1),
  [decide (Admissible 4 (fun i => (distinctRounds i).val + 1)),
    decide (Admissible 4 (fun i => (repeatedRounds i).val + 1))],
  [positiveCount (fun i => (distinctRounds i).val + 1),
    positiveCount (fun i => (repeatedRounds i).val + 1)])

example : Admissible 4 (fun i => (distinctRounds i).val + 1) ∧
    positiveCount (fun i => (distinctRounds i).val + 1) = 3 :=
  admissible_and_count_of_injective_rounds distinctRounds (by decide)

example : ¬ Admissible 4 (fun i => (repeatedRounds i).val + 1) := by decide

def injectiveRoundMaps (k r : ℕ) : Finset (Fin k → Fin r) :=
  Finset.univ.filter Function.Injective

def collidingRoundMaps (k r : ℕ) : Finset (Fin k → Fin r) :=
  Finset.univ.filter fun w => ¬ Function.Injective w

-- 7. The genuine collision fraction is 40/64=5/8, below the birthday bound 3/4.
-- Empty coordinate products still have one map, including when the round set is empty.
#eval ([((injectiveRoundMaps 3 4).card), ((collidingRoundMaps 3 4).card),
    ((injectiveRoundMaps 3 1).card), ((collidingRoundMaps 3 1).card),
    ((injectiveRoundMaps 0 0).card), ((collidingRoundMaps 0 0).card)],
  ((collidingRoundMaps 3 4).card : ℚ) / 4 ^ 3, ((3 : ℕ).choose 2 : ℚ) / 4)

example : (injectiveRoundMaps 3 4).card = 24 := by decide
example : (collidingRoundMaps 3 4).card = 40 := by decide
example : (injectiveRoundMaps 0 0).card = 1 := by decide

example : ((collidingRoundMaps 3 4).card : ℚ) / 4 ^ 3 ≤
    ((3 : ℕ).choose 2 : ℚ) / 4 := by
  rw [show (collidingRoundMaps 3 4).card = 40 by decide]
  norm_num [Nat.choose]

def oneEdgeWithIsolate : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    decide

-- 8. A reduced embedding must retain the isolated fourth source vertex.
#eval ((injectiveRoundMaps 4 3).card, (injectiveRoundMaps 4 4).card)

example : ¬ Nonempty (Embedding oneEdgeWithIsolate original) := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_embedding f.vertexMap
  norm_num at h

-- The missing explicit shadow injection is forced by the disjoint class tags.
example {k : ℕ} {V I : Type} [LinearOrder I] {F : KGraph k V}
    {R : ReducedGraph k I} (f : Embedding F R) :
    Function.Injective (fun X : Face (k - 1) V =>
      (⟨Face.map f.vertexMap X, f.faceColours (Face.map f.vertexMap X)⟩ :
        Σ Y : Face (k - 1) I, Fin (R.size Y))) := by
  intro X Y h
  apply (Face.map f.vertexMap).injective
  exact congrArg Sigma.fst h

end Phase13FiniteChecks
