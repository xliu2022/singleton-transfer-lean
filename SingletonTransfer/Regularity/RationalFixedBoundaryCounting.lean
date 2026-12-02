module

public import SingletonTransfer.Regularity.RationalReducedCounting
public import SingletonTransfer.Regularity.RationalAlphabetDensity
public import SingletonTransfer.Regularity.FixedBoundaryReducedCounting

/-! The actual fixed-boundary lift has explicit rational counting schedules. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v w
attribute [local instance] Classical.propDecidable
variable {J : Type u} [Fintype J] [LinearOrder J]

theorem rational_fixedBoundary_counting
    (r : ℕ) (F : KGraph (r+2) J) {τ : ℚ} (hτ : 0 < τ)
    (a : ℕ → ℕ) (ha1 : a 1 = 1) (ha : ∀ j, 0 < a j)
    (n : ℕ) (hn : rationalReducedCountingCutoff F τ (rationalAlphabetDensity a) ≤ n)
    (I : Type v) [Fintype I] [LinearOrder I] (V : I → Type w)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)]
    (hsize : ∀ i, Fintype.card (V i) = n)
    (P : Labeling V (r+1) a)
    (hsurj : ∀ e : Face (r+1) I, Function.Surjective (P.topLabel e))
    (G : KGraph (r+2) (Sigma V))
    (hreg : RegularCells P (fun _ => 1)
      (fun _ => (rationalReducedLowerTolerance (J := J) (r+2) (rationalAlphabetDensity a) : ℝ)))
    (hfull : ∀ p : Profile I (r+1) a, (fiber P p).Nonempty)
    (p : Profile I r a) (haTop : 0 < a (r+1))
    (e : ReducedGraph.Embedding F
      ((P.topFacePartition haTop hsurj).regularReduced
        (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
        (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
        (fun X _ => FaceTest (rationalReducedTestCount F τ (rationalAlphabetDensity a)) X)
        (rationalTopTolerance F.edges.card τ : ℝ) (τ : ℝ))) :
    ∃ E : Finset (KGraph.Embedding F G),
      fixedBoundaryCopyCoefficient F a (τ : ℝ)*(n : ℝ)^Fintype.card J ≤ E.card ∧
        ∀ f ∈ E, ∀ j, (f j).fst = e.vertexMap j := by
  let Q := rationalReducedTestCount F τ (rationalAlphabetDensity a)
  let η : ℝ := rationalReducedLowerTolerance (J := J) (r+2) (rationalAlphabetDensity a)
  let ε : ℝ := rationalTopTolerance F.edges.card τ
  have hη : 0 < η := Rat.cast_pos.mpr (rationalReducedLowerTolerance_pos (r+2) a)
  let B := P.topFacePartition haTop hsurj
  let Ω : ∀ X : Finset I, Finset (LocalVertices V X) :=
    fun X => relation (P.truncate (Nat.le_succ r)) p X
  let Htop : ∀ X : Finset I, Finset (LocalVertices V X) :=
    fun X => Ω X ∩ hostRelation G X
  let A := B.regularReduced (fun X => Ω X.val) (fun X => Htop X.val)
    (fun X _ => FaceTest Q X) ε (τ : ℝ)
  let pfull (χ : ∀ X, Fin (A.size X)) : Profile I (r + 1) a := extendProfile p χ
  let R (χ : ∀ X, Fin (A.size X)) := withTopRelations (r + 2) (relation P (pfull χ)) Htop
  let dtop (χ : ∀ X, Fin (A.size X)) (X : Face (r + 2) I) :=
    relativeDensity (Htop X.val) (relation P (pfull χ) X.val)
  have hcoefficient : fixedBoundaryCopyCoefficient F a (τ : ℝ) =
      (1/4 : ℝ)*(τ : ℝ)^F.edges.card*
        (∏ Y ∈ rationalCountingFaces (J := J) ((r+2)-1),
          (rationalAlphabetDensity a Y.card : ℝ)) := by
    simp only [fixedBoundaryCopyCoefficient, rationalCountingFaces_eq,
      rationalAlphabetDensity_cast a _ (ha _)]
  rw [hcoefficient]
  apply rational_reduced_embedding_counting F (by omega) hτ (rationalAlphabetDensity a)
    (fun j _ _ => ⟨rationalAlphabetDensity_pos a j, rationalAlphabetDensity_le_one a j⟩)
    n hn I V hsize A G R dtop _ _ e
  · intro χ Y hY hYr
    have hnot : Y.card ≠ r + 2 := by omega
    change RegularOn (withTopRelations (r + 2) (relation P (pfull χ)) Htop Y)
      (lowerDomain (withTopRelations (r + 2) (relation P (pfull χ)) Htop) Y) _ _ η
    rw [withTopRelations, ite_eq_right hnot,
      lowerDomain_withTopRelations _ _ _ Y (by omega)]
    by_cases hY1 : Y.card = 1
    · simpa only [rationalAlphabetDensity_cast a _ (ha _), hY1, ha1, Nat.cast_one, inv_one] using
        regularOn_singleton_relation P (pfull χ) ha1 Y hY1
          (FaceTest (V := V) 1 (⟨Y, rfl⟩ : Face Y.card I)) hη
    · have hΩ : (lowerDomain (relation P (pfull χ)) Y).Nonempty :=
        lowerDomain_nonempty_of_fiber_nonempty P (pfull χ) Y (by omega) (hfull _)
      simpa only [rationalAlphabetDensity_cast a _ (ha _)] using
        (regularCells_iff_faceTest P (fun _ => 1) (fun _ => η)).mp hreg
          (pfull χ) Y (by omega) (by omega) hΩ
  · intro χ X hχ
    have hselected := B.regularReduced_edge (fun X => Ω X.val) (fun X => Htop X.val)
      (fun X _ => FaceTest Q X) (Rat.cast_pos.mpr hτ).le (fun _ => Finset.inter_subset_left)
      X (A.sectionTuple χ X) hχ
    have hcell : B.cellEdges X (Ω X.val) (A.sectionTuple χ X) =
        relation P (pfull χ) X.val := by
      change B.cellEdges X (relation (P.truncate (Nat.le_succ r)) p X.val)
        (fun i => χ (KGraph.faceTuple X.val X.property i)) = _
      exact topFacePartition_cellEdges_section P haTop hsurj p χ X
    rw [hcell] at hselected
    refine ⟨⟨hselected.2.2.le, relativeDensity_le_one _ _⟩, ?_, ?_⟩
    · change RegularOn (withTopRelations (r + 2) (relation P (pfull χ)) Htop X.val)
        (lowerDomain (withTopRelations (r + 2) (relation P (pfull χ)) Htop) X.val) _ _ ε
      rw [withTopRelations, ite_eq_left X.property,
        lowerDomain_withTopRelations _ _ _ X.val X.property.le,
        lowerDomain_eq_relation_of_rank_lt P (pfull χ) X.val (by rw [X.property]; omega)]
      exact hselected.1
    · intro x hx
      change x ∈ withTopRelations (r + 2) (relation P (pfull χ)) Htop X.val at hx
      rw [withTopRelations, ite_eq_left X.property] at hx
      exact (mem_hostRelation G X.val x).mp (Finset.mem_inter.mp hx).2


end SingletonTransfer.Regularity.ComplexPartition
