module

public import SingletonTransfer.Regularity.RankTwoReducedPartition
public import SingletonTransfer.Regularity.ReducedComplexEmbedding
public import SingletonTransfer.Regularity.PolyadClique

/-!
# Actual embeddings from the rank-three regular reduced graph

The reduced classes are actual pair labels of a regular pair hierarchy.
A choice of those labels determines one coherent hierarchy profile. On
triples the relation is the original host relation. The strong embedding
theorem therefore lifts every reduced embedding into the original host,
including its isolated vertices. The top tolerance is chosen before the
pair alphabet and the lower regularity parameters.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open PartiteComplex LocalVertices FacePartition ComplexPartition

universe u v w

attribute [local instance] Classical.propDecidable

namespace PartiteComplex

variable {I : Type u} [DecidableEq I] {V : I → Type v} [∀ i, Fintype (V i)]
  {k : ℕ}

/-- Keep the actual lower relations, using original host edges at top rank. -/
def hostTopRelations (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (G : KGraph k (Sigma V)) (Y : Finset I) : Finset (LocalVertices V Y) :=
  if Y.card = k then hostRelation G Y else R Y

/-- Replacing top relations leaves every lower boundary through that rank
unchanged as an actual set. -/
theorem lowerDomain_hostTopRelations
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (G : KGraph k (Sigma V))
    (X : Finset I) (hX : X.card ≤ k) :
    lowerDomain (hostTopRelations R G) X = lowerDomain R X := by
  ext x
  rw [mem_lowerDomain, mem_lowerDomain]
  constructor <;> intro h Y hYX hY hYXcard
  · have hne : Y.card ≠ k := by omega
    simpa only [hostTopRelations, ite_eq_right hne] using h Y hYX hY hYXcard
  · have hne : Y.card ≠ k := by omega
    simpa only [hostTopRelations, ite_eq_right hne] using h Y hYX hY hYXcard

end PartiteComplex

namespace ComplexPartition

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ}

omit [LinearOrder I] in
/-- A pair section imposes no conditions on zero or one cluster. -/
theorem relation_pairSectionProfile_eq_univ (P : Labeling V 2 a) (ha1 : a 1 = 1)
    (χ : Face 2 I → Fin (a 2)) (X : Finset I) (hX : X.card ≤ 1) :
    relation P (pairSectionProfile ha1 χ) X = Finset.univ := by
  ext x
  simp only [mem_relation_pairSectionProfile, Finset.mem_univ, iff_true]
  intro e he
  have h := (Finset.card_le_card he).trans hX
  rw [e.property] at h
  omega

omit [LinearOrder I] in
/-- Every proper boundary below triples is the full actual assignment set. -/
theorem lowerDomain_pairSectionProfile_eq_univ (P : Labeling V 2 a) (ha1 : a 1 = 1)
    (χ : Face 2 I → Fin (a 2)) (X : Finset I) (hX : X.card ≤ 2) :
    lowerDomain (relation P (pairSectionProfile ha1 χ)) X = Finset.univ := by
  ext x
  simp only [mem_lowerDomain, Finset.mem_univ, iff_true]
  intro Y hYX _ hYXcard
  rw [relation_pairSectionProfile_eq_univ P ha1 χ Y (by omega)]
  exact Finset.mem_univ _

end ComplexPartition

private theorem regularOn_univ_one {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (test : Finset X → Prop) {η : ℝ} (hη : 0 < η) :
    RegularOn Finset.univ Finset.univ test 1 η := by
  apply DiscrepancyOn.regularOn (hΩ := Finset.univ_nonempty) (hδ := hη)
  intro B _ _
  simp only [discrepancy, Finset.univ_inter, one_mul, sub_self, abs_zero]
  positivity

namespace ComplexPartition

variable {J : Type u} [Fintype J] [LinearOrder J]

/-- Strong actual embedding for the regular reduced graph of a pair
hierarchy. No lifting or realizability oracle occurs in the conclusion. -/
theorem exists_top_tolerance_for_rankThree_regularReduced_embedding
    (F : KGraph 3 J) {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : ℕ) (hM : 0 < M),
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type v) [Fintype I] [LinearOrder I] (V : I → Type w)
            [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (a : ℕ → ℕ) (_ha1 : a 1 = 1) (ha2 : a 2 = M)
              (P : Labeling V 2 a)
              (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
              (G : KGraph 3 (Sigma V)),
              RegularCells P (fun _ => 1) (fun _ => η) →
              ∀ e : ReducedGraph.Embedding F
                ((P.pairFacePartition (ha2.symm ▸ hM) hsurj).regularReduced
                  (fun _ => Finset.univ) (fun X => hostRelation G X.val)
                  (fun X _ => FaceTest Q X) δ dmin),
                ∃ f : KGraph.Embedding F G, ∀ j, (f j).fst = e.vertexMap j := by
  obtain ⟨δ, hδ, hlift⟩ :=
    exists_top_tolerance_for_reduced_embedding_lift F (by decide) hdmin
  refine ⟨δ, hδ, ?_⟩
  intro M hM
  let dlow (j : ℕ) : ℝ := if j = 1 then 1 else (M : ℝ)⁻¹
  have hdlow : ∀ j, 0 < j → j < 3 → dlow j ∈ Set.Ioc (0 : ℝ) 1 := by
    intro j hj hj3
    by_cases hj1 : j = 1
    · simp only [dlow, ite_eq_left hj1, Set.mem_Ioc, zero_lt_one, le_refl, and_self]
    · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      simp only [dlow, ite_eq_right hj1, Set.mem_Ioc]
      exact ⟨inv_pos.mpr (Nat.cast_pos.mpr hM), inv_le_one_of_one_le₀ hM1⟩
  obtain ⟨η, hη, Q, hQ, N, hN, hconstruct⟩ := hlift dlow hdlow
  refine ⟨η, hη, Q, hQ, N, hN, ?_⟩
  intro n hn I instI instOrd V instV instNonempty instSigma hsize a ha1 ha2 P hsurj G hreg e
  have ha2pos : 0 < a 2 := ha2.symm ▸ hM
  let B := P.pairFacePartition ha2pos hsurj
  let A := B.regularReduced (fun _ => Finset.univ) (fun X => hostRelation G X.val)
    (fun X _ => FaceTest Q X) δ dmin
  let p (χ : ∀ X, Fin (A.size X)) : Profile I 2 a := pairSectionProfile ha1 χ
  let R (χ : ∀ X, Fin (A.size X)) := hostTopRelations (relation P (p χ)) G
  let dtop (χ : ∀ X, Fin (A.size X)) (X : Face 3 I) :=
    relativeDensity (hostRelation G X.val) (relation P (p χ) X.val)
  apply hconstruct n hn I V hsize A G R dtop _ _ e
  · intro χ Y hY hY3
    have hnot : Y.card ≠ 3 := by omega
    change RegularOn (hostTopRelations (relation P (p χ)) G Y)
      (lowerDomain (hostTopRelations (relation P (p χ)) G) Y) _ _ η
    rw [hostTopRelations, ite_eq_right hnot,
      lowerDomain_hostTopRelations _ _ Y (by omega)]
    by_cases hY1 : Y.card = 1
    · rw [relation_pairSectionProfile_eq_univ P ha1 χ Y hY1.le,
        lowerDomain_pairSectionProfile_eq_univ P ha1 χ Y (by omega)]
      simpa only [dlow, ite_eq_left hY1] using regularOn_univ_one (X := LocalVertices V Y)
        (FaceTest (V := V) 1 (⟨Y, rfl⟩ : Face Y.card I)) hη
    · have hY2 : Y.card = 2 := by omega
      have hΩ : (lowerDomain (relation P (p χ)) Y).Nonempty := by
        rw [lowerDomain_pairSectionProfile_eq_univ P ha1 χ Y hY2.le]
        exact Finset.univ_nonempty
      have hr := (regularCells_iff_faceTest P (fun _ => 1) (fun _ => η)).mp hreg
        (p χ) Y (by omega) hY2.le hΩ
      simpa [dlow, hY2, ha2] using hr
  · intro χ X hχ
    have hselected := B.regularReduced_edge (fun _ => Finset.univ)
      (fun Y => hostRelation G Y.val) (fun Y _ => FaceTest Q Y)
      hdmin.le (fun _ => Finset.subset_univ _) X (A.sectionTuple χ X) hχ
    have hcell : B.cellEdges X Finset.univ (A.sectionTuple χ X) =
        relation P (p χ) X.val := by
      change B.cell X (fun i => χ (KGraph.faceTuple X.val X.property i)) = _
      exact pairFacePartition_cell_section P ha1 ha2pos hsurj χ X
    rw [hcell] at hselected
    refine ⟨⟨hselected.2.2.le, relativeDensity_le_one _ _⟩, ?_, ?_⟩
    · change RegularOn (hostTopRelations (relation P (p χ)) G X.val)
        (lowerDomain (hostTopRelations (relation P (p χ)) G) X.val) _ _ δ
      rw [hostTopRelations, ite_eq_left X.property,
        lowerDomain_hostTopRelations _ _ X.val X.property.le,
        lowerDomain_eq_relation_of_rank_lt P (p χ) X.val (by rw [X.property]; decide)]
      exact hselected.1
    · intro x hx
      change x ∈ hostTopRelations (relation P (p χ)) G X.val at hx
      rw [hostTopRelations, ite_eq_left X.property] at hx
      exact (mem_hostRelation G X.val x).mp hx

end ComplexPartition
end SingletonTransfer.Regularity
