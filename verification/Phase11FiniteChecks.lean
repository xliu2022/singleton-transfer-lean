module

public import SingletonTransfer.Hypergraph.FaceLabelDecision
public import SingletonTransfer.Palette.FiniteSearch
public import SingletonTransfer.Palette.HomEnumeration
public import SingletonTransfer.Theorems.EffectiveFaceCompiler
public meta import SingletonTransfer.Hypergraph.FaceLabelDecision
public meta import SingletonTransfer.Palette.FiniteSearch
public meta import SingletonTransfer.Palette.HomEnumeration
public meta import SingletonTransfer.Theorems.EffectiveFaceCompiler

/-!
Executable checks of the actual face types, root-label maps, finite
homomorphism enumeration and terminating search used in the face compiler.
The evaluations are separate from the kernel-checked examples below.
-/

open SingletonTransfer

namespace Phase11FiniteChecks

def oneEdgeWithIsolate : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    decide

def oneGraph (_ : Fin 1) : KGraph 3 (Fin 4) := oneEdgeWithIsolate

def orderedTriple : Palette 3 (Fin 3) := ⟨{id}⟩

def tripleFaceColours (s : Face 2 (Fin 4)) : Fin 3 :=
  if s.val = {1, 2} then 0 else if s.val = {0, 2} then 1 else 2

-- All six faces and all 24 orders retain the isolated fourth vertex.
#eval Fintype.card (Face 2 (Fin 4))
#eval List.ofFn (fun i : Fin 3 =>
  (KGraph.faceTuple ({0, 1, 2} : Finset (Fin 4)) (by decide) i).val.sort (· ≤ ·))
#eval oneEdgeWithIsolate.facePalette.tuples.card
#eval Fintype.card (Palette.FaceFamily.Index oneGraph)
#eval Fintype.card (Palette.FaceFamily.Color oneGraph ⟨0, Equiv.refl (Fin 4)⟩)
#eval (orderedTriple.graphOfFaceColours tripleFaceColours).edges.card
#eval orderedTriple.graphOfFaceColours_colouring tripleFaceColours ⟨{1, 2}, by decide⟩

-- Empty vertex sets still have their unique nullary face.
#eval (Fintype.card (Face 0 (Fin 0)), Fintype.card (Face 2 (Fin 1)))

-- The three faces outside the edge have three independent color choices.
#eval Fintype.card (Palette.Hom oneEdgeWithIsolate.facePalette orderedTriple)
#eval Fintype.card (Palette.Hom (Palette.empty 2 (Fin 0)) (Palette.empty 2 (Fin 0)))
#eval Fintype.card (Palette.Hom (Palette.empty 2 (Fin 1)) (Palette.empty 2 (Fin 0)))

def orderedPair : Palette 2 (Fin 2) := ⟨{id}⟩

def distinctRoots : Fin 2 → Option (Fin 2) := fun v => some v
def dataOnly : Fin 2 → Option (Fin 0) := fun _ => none
def repeatedRoot : Fin 2 → Option (Fin 1) := fun _ => some 0

def rootMapCode {m q : ℕ} (ρ : Fin m → Option (Fin q)) (v : Fin m) : Bool × ℕ :=
  match Palette.rootLabellingMap ρ v with
  | .inl x => (false, x.val.val)
  | .inr r => (true, r.val)

def noRepeatedRootTest {k m q : ℕ} (P : Palette k (Fin m))
    (ρ : Fin m → Option (Fin q)) : Bool :=
  decide (∀ t ∈ P.tuples, ∀ i j r,
    ρ (t i) = some r → ρ (t j) = some r → i = j)

-- The empty-data map is defined, and distinct data colors remain distinct.
#eval (Palette.rootDataColors distinctRoots).card
#eval List.ofFn (rootMapCode distinctRoots)
#eval (Palette.rootDataColors dataOnly).card
#eval List.ofFn (rootMapCode dataOnly)
#eval (noRepeatedRootTest orderedPair distinctRoots,
  noRepeatedRootTest orderedPair dataOnly, noRepeatedRootTest orderedPair repeatedRoot)

private theorem distinctRoots_valid :
    Palette.NoRepeatedRootLabels orderedPair distinctRoots := by
  unfold Palette.NoRepeatedRootLabels
  decide

example :
    (Palette.rootLabellingHom orderedPair distinctRoots distinctRoots_valid ∘ id) ∈
      ((orderedPair.induce (Palette.rootDataColors distinctRoots)).rootExtension 2).tuples :=
  (Palette.rootLabellingHom orderedPair distinctRoots distinctRoots_valid).map_tuple
    id (by simp [orderedPair])

example : ∃ t ∈ orderedPair.tuples, ∃ i j : Fin 2, ∃ r : Fin 1,
    i ≠ j ∧ repeatedRoot (t i) = some r ∧ repeatedRoot (t j) = some r := by
  apply (Palette.not_noRepeatedRootLabels_iff orderedPair repeatedRoot).mp
  unfold Palette.NoRepeatedRootLabels
  decide

example : Fintype.card (Face 0 (Fin 0)) = 1 := by decide

-- Canonical Ramsey permits an empty original color type, d = 0 and b = 0.
example :
    ∃ n : ℕ, ∃ D : Face 0 (Fin n) → Option (Fin 0),
      ∀ χ : Face 0 (Fin n) → Fin 1,
        ∃ f : Fin 0 ↪o Fin n,
          (∀ s, D (Face.map f.toEmbedding s) = none) ∧
          ∃ ρ : Fin 0 → Fin 1, ∀ s c,
            (none : Option (Fin 0)) = some c →
              χ (Face.map f.toEmbedding s) = ρ c :=
  Ramsey.exists_canonical_faces (fun _ : Face 0 (Fin 0) => (none : Option (Fin 0))) (Fin 1)

def singleEdge : KGraph 2 (Fin 2) where
  edges := {Finset.univ}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    simp

def singleEdgeFamily (_ : Fin 1) : KGraph 2 (Fin 2) := singleEdge
def oneColourPair : Palette 2 (Fin 1) := ⟨{fun _ => 0}⟩
def constantFaceColour (n : ℕ) : Face 1 (Fin n) → Fin 1 := fun _ => 0
def starLabels : Face 1 (Fin 2) → Option (Fin 0) := fun _ => none
def sameRootLabels : Face 1 (Fin 2) → Option (Fin 1) := fun _ => some 0

-- The label decision checks actual injective graph copies, not homomorphisms.
#eval decide (KGraph.RepeatedRoot singleEdge starLabels)
#eval decide (KGraph.AllStarCopy singleEdge singleEdge starLabels)
#eval decide (KGraph.RepeatedRoot singleEdge sameRootLabels)
#eval decide (KGraph.AllStarCopy singleEdge singleEdge sameRootLabels)

-- The first successful host has two vertices. Both earlier sizes are rejected.
#eval List.ofFn (fun n : Fin 3 =>
  decide (Palette.faceRealizationTest singleEdgeFamily oneColourPair 0 n.val
    (constantFaceColour n.val)))
#eval List.ofFn (fun n : Fin 3 =>
  (Palette.faceRealizationCandidates singleEdgeFamily oneColourPair 0 n.val).card)

private theorem smallRealization :
    Palette.faceRealizationTest singleEdgeFamily oneColourPair 0 2 (constantFaceColour 2) := by
  decide

private theorem smallRealization_exists :
    ∃ n, ∃ χ, Palette.faceRealizationTest singleEdgeFamily oneColourPair 0 n χ :=
  ⟨2, constantFaceColour 2, smallRealization⟩

private theorem oneColourPair_obstruction (T : FinitePalette 2)
    (hT : Palette.RootClass (Palette.FaceFamily.palette singleEdgeFamily) 0 T.palette) :
    ¬ Nonempty (Palette.Hom oneColourPair T.palette) := by
  rintro ⟨f⟩
  let j : Palette.FaceFamily.Index singleEdgeFamily := ⟨0, Equiv.refl (Fin 2)⟩
  let g : Palette.Hom (Palette.FaceFamily.palette singleEdgeFamily j) oneColourPair :=
    { toFun := fun _ => 0
      map_tuple := by intro t ht; simp [oneColourPair, Function.comp_def] }
  exact (Palette.rootClass_zero_iff.mp hT) j ⟨f.comp g⟩

#eval Palette.firstFaceRealizationSize singleEdgeFamily oneColourPair 0 smallRealization_exists

example : Palette.firstFaceRealizationSize singleEdgeFamily oneColourPair 0
    smallRealization_exists ≤ 2 :=
  Palette.firstFaceRealizationSize_min singleEdgeFamily oneColourPair 0
    smallRealization_exists 2 (constantFaceColour 2) smallRealization

-- The full compiler also applies to this explicit palette obstruction.
example : ∃ n : ℕ, ∃ H : KGraph 2 (Fin n),
    H.edges.Nonempty ∧ Nonempty (KGraph.FaceColouring H oneColourPair) := by
  obtain ⟨n, H, hH, hcolour, _, _⟩ :=
    Palette.exists_face_compiler singleEdgeFamily oneColourPair (q := 0)
      (by decide) (by intro i; simp [singleEdgeFamily, singleEdge]) oneColourPair_obstruction
  exact ⟨n, H, hH, hcolour⟩

def pairWithIsolate : KGraph 2 (Fin 3) where
  edges := {{0, 1}}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    decide

def isolatedPairFamily (_ : Fin 1) : KGraph 2 (Fin 3) := pairWithIsolate

private theorem isolatedRealization_exists :
    ∃ n, ∃ χ, Palette.faceRealizationTest isolatedPairFamily oneColourPair 0 n χ :=
  ⟨3, constantFaceColour 3, by decide⟩

-- A two-vertex edge is insufficient: the source isolated vertex must embed too.
#eval List.ofFn (fun n : Fin 4 =>
  (Palette.faceRealizationCandidates isolatedPairFamily oneColourPair 0 n.val).card)
#eval Palette.firstFaceRealizationSize isolatedPairFamily oneColourPair 0
  isolatedRealization_exists

example : ¬ Palette.faceRealizationTest isolatedPairFamily oneColourPair 0 2
    (constantFaceColour 2) := by decide

def finiteOneColourPair : FinitePalette 2 := ⟨1, oneColourPair⟩

private theorem singleEdgeFamily_nonempty : ∀ i, (singleEdgeFamily i).edges.Nonempty := by
  intro i
  simp [singleEdgeFamily, singleEdge]

def compiledPair := FinitePalette.faceCompiler singleEdgeFamily finiteOneColourPair
  (by decide) singleEdgeFamily_nonempty oneColourPair_obstruction

-- Execute the final compiler: its Ramsey termination proof is supplied internally.
#eval (FinitePalette.faceCompilerOrder singleEdgeFamily finiteOneColourPair
  (by decide) singleEdgeFamily_nonempty oneColourPair_obstruction, compiledPair.edges.card)

example : compiledPair.edges.Nonempty :=
  FinitePalette.faceCompiler_edges_nonempty singleEdgeFamily finiteOneColourPair
    (by decide) singleEdgeFamily_nonempty oneColourPair_obstruction

end Phase11FiniteChecks
