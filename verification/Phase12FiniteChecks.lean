module

public import SingletonTransfer.Density.FaceSampling
public import SingletonTransfer.Density.FaceInfluence
public import SingletonTransfer.Theorems.UniformPaletteTransfer
public meta import SingletonTransfer.Density.FaceSampling
public meta import SingletonTransfer.Density.FaceInfluence
public meta import SingletonTransfer.Theorems.UniformPaletteTransfer

/-!
Finite checks of the actual coordinate-test spaces and generated hypergraphs.
The evaluations exercise empty face types, repeated vertex tuples, ordered
deletion colours, ambient isolated vertices and the executable palette encoding.
They do not run the large-parameter uniform graph search.
-/

@[expose] public section

open SingletonTransfer

namespace Phase12FiniteChecks

def asymmetricTriple : Palette 3 (Fin 3) := ⟨{id}⟩

def deletionColours (s : Face 2 (Fin 3)) : Fin 3 :=
  if s.val = {1, 2} then 0 else if s.val = {0, 2} then 1 else 2

def reversedColours (s : Face 2 (Fin 3)) : Fin 3 := Fin.rev (deletionColours s)

def generatedTriple : KGraph 3 (Fin 3) := asymmetricTriple.graphOfFaceColours deletionColours

def repeatedTuple : Fin 3 → Fin 3 := fun i => if i = 2 then 1 else 0

-- The palette is asymmetric: only the specified deletion order is accepted.
#eval List.ofFn (fun i : Fin 3 => deletionColours
  (KGraph.faceTuple (Finset.univ : Finset (Fin 3)) (by decide) i))
#eval (generatedTriple.edges.card,
  (asymmetricTriple.graphOfFaceColours reversedColours).edges.card)

example : (Fin.rev : Fin 3 → Fin 3) ∉ asymmetricTriple.tuples := by decide

-- There are 27 ordered tuples, six ordered edges, and no repeated-vertex edge.
#eval ((TestSystem.domain (TestSystem.completeLayer 3)
  (TestSystem.Relations.full _ : TestSystem.Relations _ (Fin 3))).card,
  TestSystem.edgeCount generatedTriple (TestSystem.completeLayer 3) (TestSystem.Relations.full _),
  decide (repeatedTuple ∈ generatedTriple.toPalette.tuples))

example : repeatedTuple ∉ generatedTriple.toPalette.tuples := by
  intro h
  have hinj := generatedTriple.toPalette_rainbow repeatedTuple h
  have heq : repeatedTuple 0 = repeatedTuple 1 := rfl
  exact (by decide : (0 : Fin 3) ≠ 1) (hinj heq)

def firstCoordinateZero : TestSystem.Relations (TestSystem.completeLayer 3) (Fin 3) :=
  fun U => Finset.univ.filter fun y => ∀ i : U.val, i.val = 0 → y i = 0

-- A genuine restricted test domain contains nine tuples but only two edges.
#eval ((TestSystem.domain (TestSystem.completeLayer 3) firstCoordinateZero).card,
  TestSystem.edgeCount generatedTriple (TestSystem.completeLayer 3) firstCoordinateZero)

example : (TestSystem.domain (TestSystem.completeLayer 3) firstCoordinateZero).card = 9 := by
  decide

-- No tests means the whole ambient tuple space, not an empty domain.
#eval ((TestSystem.domain (∅ : TestSystem 3)
  (TestSystem.Relations.full _ : TestSystem.Relations _ (Fin 3))).card,
  TestSystem.edgeCount generatedTriple ∅ (TestSystem.Relations.full _))

def emptyFaceColours (s : Face 2 (Fin 1)) : Fin 0 :=
  False.elim (by
    have h := Finset.card_le_univ s.val
    have hs := s.property
    simp only [Fintype.card_fin] at h
    omega)

def emptyPalette : Palette 3 (Fin 0) := ⟨∅⟩

-- An empty two-face type has one assignment to the empty colour set.
-- In contrast, the empty vertex set has one nullary face, not zero.
#eval (Fintype.card (Face 2 (Fin 1)), Fintype.card (Face 2 (Fin 1) → Fin 0),
  (emptyPalette.graphOfFaceColours emptyFaceColours).edges.card,
  Fintype.card (Face 0 (Fin 0)), Fintype.card (Face 0 (Fin 0) → Fin 0))

example : Fintype.card (Face 2 (Fin 1) → Fin 0) = 1 := by decide
example : Fintype.card (Face 0 (Fin 0) → Fin 0) = 0 := by decide

-- These enumerate the actual dependent relation collections.
#eval (Fintype.card (TestSystem.Relations (TestSystem.completeLayer 3) (Fin 2)),
  Fintype.card (TestSystem.Relations (TestSystem.completeLayer 3) (Fin 0)),
  Fintype.card (TestSystem.Relations (TestSystem.completeLayer 2) (Fin 0)))

example : Fintype.card (TestSystem.Relations (TestSystem.completeLayer 3) (Fin 2)) = 64 := by
  rw [TestSystem.card_relations_completeLayer]
  norm_num

example : Fintype.card (TestSystem.Relations (TestSystem.completeLayer 2) (Fin 0)) = 2 := by
  rw [TestSystem.card_relations_completeLayer]
  norm_num

-- The exact count theorem also covers larger test systems without enumeration.
example : Fintype.card (TestSystem.Relations (TestSystem.completeLayer 4) (Fin 2)) =
    16777216 := by
  rw [TestSystem.card_relations_completeLayer]
  norm_num [Nat.choose]

def edgeWithIsolate : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    decide

def inputFamily (_ : Fin 1) : KGraph 3 (Fin 4) := edgeWithIsolate

-- The isolated vertex still contributes ambient faces and vertex orders.
#eval (UniformPaletteTransfer.colourBound 3 (fun _ : Fin 1 => Fin 4),
  Fintype.card (Palette.FaceFamily.Index inputFamily))

example : UniformPaletteTransfer.computedThreshold 3 (fun _ : Fin 1 => Fin 4) =
    SelectorParameters.Q 3 6 := by
  rw [UniformPaletteTransfer.computedThreshold_eq]
  rfl

def unaryPalette : Palette 1 (Fin 1) := ⟨{fun _ => 0}⟩

def encodedUnary := Palette.GuardedCatalogue.encodedProduct
  (fun _ : Fin 1 => unaryPalette) 0 1 1 (0 : ℚ) false

-- Execute the whole guarded-product encoding, including dependent colour types.
#eval (encodedUnary.order, encodedUnary.palette.tuples.card)

end Phase12FiniteChecks
