module

public import SingletonTransfer.Regularity.VertexClassLabeling
public import SingletonTransfer.Regularity.FiberFaceTests

/-! Kernel checks for actual vertex-class restriction and its rank condition. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase23VertexRestrictionChecks

open LocalVertices PartiteComplex FacePartition

local instance : DecidableEq (Fin 0) := Classical.decEq _
local instance : DecidableEq (Fin 1) := Classical.decEq _
local instance : DecidableEq (Fin 2) := Classical.decEq _

private def zeroEmbedding {I : Type} (_ : I) : Fin 1 ↪ Fin 2 where
  toFun := fun _ => 0
  inj' := fun _ _ _ => Subsingleton.elim _ _

private def emptyEmbedding {I : Type} (_ : I) : Fin 0 ↪ Fin 2 where
  toFun := Fin.elim0
  inj' := fun x => Fin.elim0 x

private def binaryFace : Face 2 (Fin 2) := ⟨Finset.univ, by simp⟩
private def unaryFace : Face 1 (Fin 1) := ⟨Finset.univ, by simp⟩

private def fullRelations (X : Finset (Fin 2)) :
    Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X) := Finset.univ

private theorem full_lowerDomain (X : Finset (Fin 2)) :
    lowerDomain fullRelations X = Finset.univ := by
  ext x
  simp [mem_lowerDomain, fullRelations]

/-- Empty subclasses give an empty product box and an empty actual lower domain. -/
example : vertexBox emptyEmbedding binaryFace.val = ∅ ∧
    lowerDomain (vertexPullbackRelations emptyEmbedding fullRelations) binaryFace.val = ∅ := by
  constructor
  · ext a
    simp only [mem_vertexBox, Finset.notMem_empty, iff_false]
    rintro ⟨x, _⟩
    exact Fin.elim0 (x ⟨0, by simp [binaryFace]⟩)
  · ext x
    exact Fin.elim0 (x ⟨0, by simp [binaryFace]⟩)

/-- A genuinely smaller box has one assignment inside an old space of four;
restriction intersects each arbitrary old relation with exactly that box. -/
example (R : ∀ X : Finset (Fin 2),
    Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X)) :
    (vertexPullbackRelations zeroEmbedding R binaryFace.val).image
        (mapEmbedding zeroEmbedding binaryFace.val) = R binaryFace.val ∩
          vertexBox zeroEmbedding binaryFace.val ∧
      (vertexBox zeroEmbedding binaryFace.val).card = 1 ∧
      Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 2) binaryFace.val) = 4 := by
  refine ⟨image_vertexPullbackRelations _ _ _, ?_, ?_⟩
  · rw [card_vertexBox]
    simp [LocalVertices]
  · norm_num [LocalVertices, binaryFace, Fintype.card_fun]

/-- A three-test union on a proper subclass remains a three-test union. -/
example {B : Finset (LocalVertices (fun _ : Fin 2 => Fin 1) binaryFace.val)}
    (hB : FaceTest 3 binaryFace B) :
    FaceTest 3 binaryFace (B.image (mapEmbedding zeroEmbedding binaryFace.val)) := by
  exact hB.image_mapEmbedding zeroEmbedding (by decide) binaryFace

/-- The actual new-to-old lower-boundary ratio is one quarter, so the
slicing theorem gives exactly four times the original error. -/
example (d δ : ℝ) (hδ : 0 ≤ δ)
    (hreg : RegularOn (fullRelations binaryFace.val) (lowerDomain fullRelations binaryFace.val)
      (FaceTest 3 binaryFace) d δ) :
    RegularOn (vertexPullbackRelations zeroEmbedding fullRelations binaryFace.val)
      (lowerDomain (vertexPullbackRelations zeroEmbedding fullRelations) binaryFace.val)
      (FaceTest 3 binaryFace) d (4 * δ) := by
  have hsize : (1 / 4 : ℝ) * ((lowerDomain fullRelations binaryFace.val).card : ℝ) ≤
      (lowerDomain (vertexPullbackRelations zeroEmbedding fullRelations) binaryFace.val).card := by
    rw [card_lowerDomain_vertexPullbackRelations, full_lowerDomain,
      Finset.univ_inter, card_vertexBox]
    norm_num [LocalVertices, binaryFace]
  have ht := regularOn_vertexPullbackRelations_face zeroEmbedding fullRelations binaryFace
    (by decide) hreg hδ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hsize
  simpa only [show δ / (1 / 4 : ℝ) = 4 * δ by ring] using ht

/-- Rank one really is different: the new full unary test maps to a proper
singleton, which no test on codimension-zero faces can distinguish. -/
example : FaceTest (V := fun _ : Fin 1 => Fin 1) 1 unaryFace Finset.univ ∧
    ¬ FaceTest 1 unaryFace (vertexBox zeroEmbedding unaryFace.val) := by
  refine ⟨faceTest_one_univ (by decide) unaryFace, ?_⟩
  intro htest
  obtain ⟨S, hS⟩ := (faceTest_one_iff_cliqueDomain (by decide) unaryFace _).mp htest
  let z : LocalVertices (fun _ : Fin 1 => Fin 2) unaryFace.val := fun _ => 0
  let o : LocalVertices (fun _ : Fin 1 => Fin 2) unaryFace.val := fun _ => 1
  have hz : z ∈ cliqueDomain S unaryFace.val := by
    rw [hS]
    exact (mem_vertexBox _ _ _).mpr ⟨fun _ => 0, rfl⟩
  have ho : o ∈ cliqueDomain S unaryFace.val := by
    apply (mem_cliqueDomain _ _ _).mpr
    intro Y hYX
    have he : Y.val = ∅ := Finset.card_eq_zero.mp Y.property
    have hr : restrict hYX o = restrict hYX z := by
      funext i
      have hne : Y.val.Nonempty := ⟨i.val, i.property⟩
      exact (hne.ne_empty he).elim
    rw [hr]
    exact (mem_cliqueDomain _ _ _).mp hz Y hYX
  rw [hS] at ho
  obtain ⟨x, hx⟩ := (mem_vertexBox _ _ _).mp ho
  have hc := congrFun hx (⟨0, by simp [unaryFace]⟩ : unaryFace.val)
  have h01 : (0 : Fin 2) = 1 := hc
  have hn : (0 : ℕ) = 1 := congrArg Fin.val h01
  omega

end SingletonTransfer.Regularity.Phase23VertexRestrictionChecks
