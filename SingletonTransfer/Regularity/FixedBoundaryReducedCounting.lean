module

public import SingletonTransfer.Regularity.FixedBoundaryReducedEmbedding
public import SingletonTransfer.Regularity.ReducedComplexCounting

/-!
# Counted lifts from actual fixed-boundary reduced graphs

Every selected reduced embedding gives an explicit positive proportion
of actual original-host embeddings. The top tolerance is fixed before
all lower alphabets and the counted family retains its cluster types.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J] [LinearOrder J]

/-- The actual strong-counting coefficient after fixing the entire
lower alphabet. It includes the target's isolated vertices through the
complete lower face system. -/
def fixedBoundaryCopyCoefficient {k : ℕ} (F : KGraph k J)
    (a : ℕ → ℕ) (dmin : ℝ) : ℝ :=
  (1 / 4 : ℝ) * dmin ^ F.edges.card *
    ∏ Y ∈ completeFaces (I := J) (k - 1), (a Y.card : ℝ)⁻¹

omit [LinearOrder J] in
/-- Every positive alphabet and positive top density gives a positive
actual proportion of embeddings. -/
theorem fixedBoundaryCopyCoefficient_pos {k : ℕ} (F : KGraph k J)
    (a : ℕ → ℕ) (ha : ∀ j, 0 < a j) {dmin : ℝ} (hdmin : 0 < dmin) :
    0 < fixedBoundaryCopyCoefficient F a dmin := by
  unfold fixedBoundaryCopyCoefficient
  exact mul_pos (mul_pos (by norm_num) (pow_pos hdmin _))
    (Finset.prod_pos fun Y _ => inv_pos.mpr (Nat.cast_pos.mpr (ha Y.card)))

/-- The top tolerance is chosen before the entire lower alphabet vector.
Every actual reduced embedding above a fixed lower profile lifts through
the same hierarchy into the original host. -/
theorem exists_top_tolerance_for_fixedBoundary_regularReduced_counting
    (r : ℕ) (F : KGraph (r + 2) J) (_hr : 1 ≤ r) {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℕ → ℕ), a 1 = 1 →
      (∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type v) [Fintype I] [LinearOrder I] (V : I → Type w)
            [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (P : Labeling V (r + 1) a)
              (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
              (G : KGraph (r + 2) (Sigma V)),
              RegularCells P (fun _ => 1) (fun _ => η) →
              (∀ p : Profile I (r + 1) a, (fiber P p).Nonempty) →
              ∀ (p : Profile I r a)
                (haTop : 0 < a (r + 1)),
                ∀ e : ReducedGraph.Embedding F
                  ((P.topFacePartition haTop hsurj).regularReduced
                    (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
                    (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
                    (fun X _ => FaceTest Q X) ε dmin),
                  ∃ E : Finset (KGraph.Embedding F G),
                    fixedBoundaryCopyCoefficient F a dmin * (n : ℝ) ^ Fintype.card J ≤ E.card ∧
                    ∀ f ∈ E, ∀ j, (f j).fst = e.vertexMap j := by
  obtain ⟨ε, hε, hlift⟩ :=
    exists_top_tolerance_for_reduced_embedding_counting F (by omega) hdmin
  refine ⟨ε, hε, ?_⟩
  intro a ha1 ha
  let dlow : ℕ → ℝ := fun j => (a j : ℝ)⁻¹
  have hdlow : ∀ j, 0 < j → j < r + 2 → dlow j ∈ Set.Ioc (0 : ℝ) 1 := by
    intro j hj hjr
    have haj : 0 < a j := by
      by_cases hj1 : j = 1
      · simpa only [hj1, ha1] using Nat.zero_lt_one
      · exact ha j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact ⟨inv_pos.mpr (Nat.cast_pos.mpr haj),
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr haj)⟩
  obtain ⟨η, hη, Q, hQ, N, hN, hconstruct⟩ := hlift dlow hdlow
  refine ⟨η, hη, Q, hQ, N, hN, ?_⟩
  intro n hn I instIndex instOrder V instVertex instNonempty instSigma hsize
    P hsurj G hreg hfull p haTop e
  let B := P.topFacePartition haTop hsurj
  let Ω : ∀ X : Finset I, Finset (LocalVertices V X) :=
    fun X => relation (P.truncate (Nat.le_succ r)) p X
  let Htop : ∀ X : Finset I, Finset (LocalVertices V X) :=
    fun X => Ω X ∩ hostRelation G X
  let A := B.regularReduced (fun X => Ω X.val) (fun X => Htop X.val)
    (fun X _ => FaceTest Q X) ε dmin
  let pfull (χ : ∀ X, Fin (A.size X)) : Profile I (r + 1) a := extendProfile p χ
  let R (χ : ∀ X, Fin (A.size X)) := withTopRelations (r + 2) (relation P (pfull χ)) Htop
  let dtop (χ : ∀ X, Fin (A.size X)) (X : Face (r + 2) I) :=
    relativeDensity (Htop X.val) (relation P (pfull χ) X.val)
  apply hconstruct n hn I V hsize A G R dtop _ _ e
  · intro χ Y hY hYr
    have hnot : Y.card ≠ r + 2 := by omega
    change RegularOn (withTopRelations (r + 2) (relation P (pfull χ)) Htop Y)
      (lowerDomain (withTopRelations (r + 2) (relation P (pfull χ)) Htop) Y) _ _ η
    rw [withTopRelations, ite_eq_right hnot,
      lowerDomain_withTopRelations _ _ _ Y (by omega)]
    by_cases hY1 : Y.card = 1
    · simpa only [dlow, hY1, ha1, Nat.cast_one, inv_one] using
        regularOn_singleton_relation P (pfull χ) ha1 Y hY1
          (FaceTest (V := V) 1 (⟨Y, rfl⟩ : Face Y.card I)) hη
    · have hΩ : (lowerDomain (relation P (pfull χ)) Y).Nonempty :=
        lowerDomain_nonempty_of_fiber_nonempty P (pfull χ) Y (by omega) (hfull _)
      exact (regularCells_iff_faceTest P (fun _ => 1) (fun _ => η)).mp hreg
        (pfull χ) Y (by omega) (by omega) hΩ
  · intro χ X hχ
    have hselected := B.regularReduced_edge (fun X => Ω X.val) (fun X => Htop X.val)
      (fun X _ => FaceTest Q X) hdmin.le (fun _ => Finset.inter_subset_left)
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
