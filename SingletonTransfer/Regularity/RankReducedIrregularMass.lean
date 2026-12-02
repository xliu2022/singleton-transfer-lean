module

public import SingletonTransfer.Regularity.RankOriginalLowerProfileCleaning
public import SingletonTransfer.Regularity.LocalTopSectionCoordinates
public import SingletonTransfer.Regularity.PolyadRegularity

/-!
# Actual irregular mass above one fixed lower profile

The reduced tuples and local top sections are genuinely equivalent. A
tuple outside the one all-colour exceptional event is regular for every
original source colour on its actual cell. Summing the true cell sizes
then converts a bad-section fraction into the corresponding irregular
assignment mass, with only the actual largest-cell factor.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- Restricting a source to a set containing the entire tested cell does
not change its relative regularity or its actual density on that cell. -/
theorem regularOn_inter_superset_iff {X : Type u} [DecidableEq X]
    {E Ω C : Finset X} {test : Finset X → Prop} {ε : ℝ} (hC : C ⊆ Ω) :
    RegularOn (Ω ∩ E) C test (relativeDensity (Ω ∩ E) C) ε ↔
      RegularOn E C test (relativeDensity E C) ε := by
  have hinter (D : Finset X) (hD : D ⊆ Ω) : (Ω ∩ E) ∩ D = E ∩ D := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hD h.2, h.1⟩, h.2⟩⟩
  constructor <;> intro h D htest hDC hlarge
  · simpa only [relativeDensity, hinter D (hDC.trans hC), hinter C hC] using
      h D htest hDC hlarge
  · simpa only [relativeDensity, hinter D (hDC.trans hC), hinter C hC] using
      h D htest hDC hlarge

namespace ComplexPartition

open PartiteComplex LocalVertices FacePartition

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {r c q : ℕ}

/-- A good actual top section gives original-source regularity on the
exact reduced cell over the prescribed common lower profile. -/
theorem topFacePartition_regular_of_not_bad_top_section
    (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
    (p : Profile I r a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (j : Fin c) (ε : ℝ) (e : Face (r + 2) I)
    (z : (P.topFacePartition hatop hsurj).Profile e)
    (hgood : localTopSectionEquiv e (a (r + 1)) z ∉
      sourceIrregularTopSections P f q ε e (restrictProfile p e.val)) :
    (P.topFacePartition hatop hsurj).PolyadRegular e
      (relation (P.truncate (Nat.le_succ r)) p e.val)
      (relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) j)
      (fun _ => FaceTest q e) ε z := by
  let B := P.topFacePartition hatop hsurj
  let Ω := relation (P.truncate (Nat.le_succ r)) p e.val
  have hreg := (not_mem_sourceIrregularTopSections_iff P f q ε e
    (restrictProfile p e.val) (localTopSectionEquiv e (a (r + 1)) z)).mp hgood j
  have hcell := topFacePartition_cellEdges_eq_local_fiber P hatop hsurj p e z
  rw [← local_labelCell_eq_fiber] at hcell
  change RegularOn (Ω ∩ labelCell (f e) j) (B.cellEdges e Ω z) (FaceTest q e)
    (relativeDensity (Ω ∩ labelCell (f e) j) (B.cellEdges e Ω z)) ε
  apply (regularOn_inter_superset_iff (Finset.filter_subset _ Ω)).mpr
  change RegularOn (labelCell (f e) j) (B.cellEdges e Ω z) (FaceTest q e)
    (relativeDensity (labelCell (f e) j) (B.cellEdges e Ω z)) ε
  rw [hcell]
  exact hreg

/-- A true bad-section fraction and actual upper cell size control the
whole irregular mass for each original source colour. -/
theorem topFacePartition_irregularMass_le_of_bad_sections
    (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
    (p : Profile I r a)
    (f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c)
    (j : Fin c) (ε : ℝ) (e : Face (r + 2) I) {U β : ℝ} (hU : 0 ≤ U)
    (hupper : ∀ z : (P.topFacePartition hatop hsurj).Profile e,
      (((P.topFacePartition hatop hsurj).cellEdges e
        (relation (P.truncate (Nat.le_succ r)) p e.val) z).card : ℝ) ≤ U)
    (hbad : ProfileMass.fraction
      (sourceIrregularTopSections P f q ε e (restrictProfile p e.val)) ≤ β) :
    (P.topFacePartition hatop hsurj).irregularMass e
      (relation (P.truncate (Nat.le_succ r)) p e.val)
      ((P.topFacePartition hatop hsurj).PolyadRegular e
        (relation (P.truncate (Nat.le_succ r)) p e.val)
        (relation (P.truncate (Nat.le_succ r)) p e.val ∩ labelCell (f e) j)
        (fun _ => FaceTest q e) ε) ≤
      β * U * Fintype.card ((P.topFacePartition hatop hsurj).Profile e) := by
  let B := P.topFacePartition hatop hsurj
  let Ω := relation (P.truncate (Nat.le_succ r)) p e.val
  let regular := B.PolyadRegular e Ω (Ω ∩ labelCell (f e) j) (fun _ => FaceTest q e) ε
  let bad := sourceIrregularTopSections P f q ε e (restrictProfile p e.val)
  let eqv : B.Profile e ≃ (Face (r + 1) e.val → Fin (a (r + 1))) :=
    localTopSectionEquiv e (a (r + 1))
  have hpoint (z : B.Profile e) :
      (if regular z then 0 else ((B.cellEdges e Ω z).card : ℝ)) ≤
        if eqv z ∈ bad then U else 0 := by
    by_cases hb : eqv z ∈ bad
    · simp only [hb, ite_true]
      split_ifs
      · exact hU
      · exact hupper z
    · have hr : regular z := topFacePartition_regular_of_not_bad_top_section
        P hatop hsurj p f j ε e z hb
      simp only [hr, hb, ite_true, ite_false, le_refl]
  have hcountpos : (0 : ℝ) < Fintype.card (B.Profile e) := by
    rw [topFacePartition_profile_card P hatop hsurj e]
    exact Nat.cast_pos.mpr (pow_pos hatop _)
  have hcard : Fintype.card (B.Profile e) =
      Fintype.card (Face (r + 1) e.val → Fin (a (r + 1))) := Fintype.card_congr eqv
  have hbadcard : (bad.card : ℝ) ≤ β * Fintype.card (B.Profile e) := by
    change (bad.card : ℝ) / Fintype.card (Face (r + 1) e.val → Fin (a (r + 1))) ≤ β at hbad
    rw [← hcard] at hbad
    exact (div_le_iff₀ hcountpos).mp hbad
  calc
    _ ≤ ∑ z : B.Profile e, if eqv z ∈ bad then U else 0 :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = ∑ χ : (Face (r + 1) e.val → Fin (a (r + 1))), if χ ∈ bad then U else 0 :=
      eqv.sum_comp (fun χ => if χ ∈ bad then U else 0)
    _ = U * bad.card := by simp only [Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ U * (β * Fintype.card (B.Profile e)) := mul_le_mul_of_nonneg_left hbadcard hU
    _ = _ := by ring

end ComplexPartition

end SingletonTransfer.Regularity
