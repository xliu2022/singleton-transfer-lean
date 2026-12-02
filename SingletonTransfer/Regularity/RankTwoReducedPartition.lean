module

public import SingletonTransfer.Regularity.RankTwoBoundaryVolumes
public import SingletonTransfer.Regularity.HierarchyFaceEncodingExact
public import SingletonTransfer.Regularity.PolyadRegularity
public import SingletonTransfer.Regularity.LocalPairProfileRead

/-!
# The actual reduced face partition of a balanced pair hierarchy

Every pair label is realized by global profile balance. With a unique
unary label, the labels on the three pairs of a triple specify exactly one
complete local hierarchy profile. The resulting face partition has exactly
`a 2` vertices in every reduced class, and every actual triple polyad has
the nominal volume `n^3 / (a 2)^3`, with the original balance error.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {a : ℕ → ℕ}

omit [LinearOrder I] in
/-- Balance realizes every prescribed top label in its actual face. -/
theorem BalancedProfiles.topLabel_surjective {r : ℕ} {P : Labeling V (r + 1) a}
    {σ : ℝ} (h : BalancedProfiles P σ) (hσ : σ < 1) (e : Face (r + 1) I) :
    Function.Surjective (P.topLabel e) := by
  intro j
  let x : ∀ i, V i := Classical.choice inferInstance
  let p := Function.update (ofAssignment P x) (topFace e)
    (Fin.cast (congrArg a e.property.symm) j)
  obtain ⟨y, hy⟩ := h.fiber_nonempty hσ p
  refine ⟨LocalVertices.globalRestrict y e.val, ?_⟩
  have hy' := congrFun ((mem_fiber P p y).mp hy) (topFace e)
  have he : P.label (topFace e) (LocalVertices.globalRestrict y e.val) =
      Fin.cast (congrArg a e.property.symm) j := by
    simpa only [ofAssignment, p, Function.update_self] using hy'
  apply Fin.ext
  simpa only [Labeling.topLabel, Fin.val_cast] using congrArg Fin.val he

/-- The reduced pair classes are the original hierarchy labels themselves. -/
abbrev Labeling.pairFacePartition (P : Labeling V 2 a) (ha2 : 0 < a 2)
    (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e)) :
    FacePartition 3 I V where
  size _ := a 2
  size_pos _ := ha2
  label e := P.topLabel e
  label_surjective := hsurj

/-- A section of the pair classes determines one coherent full hierarchy
profile, since all unary labels are unique. -/
def pairSectionProfile (ha1 : a 1 = 1) (χ : Face 2 I → Fin (a 2)) :
    Profile I 2 a := fun Y =>
  if hY : Y.val.card = 2 then Fin.cast (congrArg a hY.symm) (χ ⟨Y.val, hY⟩)
  else ⟨0, by
    have h := (mem_completeFaces 2 Y.val).mp Y.property
    have hcard : Y.val.card = 1 := by omega
    rw [hcard, ha1]
    decide⟩

omit [LinearOrder I] in
theorem topProfileLabel_pairSectionProfile (ha1 : a 1 = 1)
    (χ : Face 2 I → Fin (a 2)) (e : Face 2 I) :
    topProfileLabel (pairSectionProfile ha1 χ) e = χ e := by
  apply Fin.ext
  simp only [topProfileLabel, pairSectionProfile, dite_eq_left e.property, Fin.val_cast]

omit [LinearOrder I] [∀ i, Nonempty (V i)] in
/-- On every actual index set, a section profile imposes just its pair labels. -/
theorem mem_relation_pairSectionProfile (P : Labeling V 2 a) (ha1 : a 1 = 1)
    (χ : Face 2 I → Fin (a 2)) (X : Finset I) (x : LocalVertices V X) :
    x ∈ relation P (pairSectionProfile ha1 χ) X ↔
      ∀ e : Face 2 I, ∀ he : e.val ⊆ X,
        P.topLabel e (LocalVertices.restrict he x) = χ e := by
  rw [mem_relation]
  constructor
  · intro h e he
    have heq := h (topFace e) he
    have := congrArg (Fin.cast (congrArg a e.property)) heq
    change P.topLabel e (LocalVertices.restrict he x) =
      topProfileLabel (pairSectionProfile ha1 χ) e at this
    rwa [topProfileLabel_pairSectionProfile] at this
  · intro h Y hYX
    by_cases hY : Y.val.card = 2
    · have heq := h ⟨Y.val, hY⟩ hYX
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simpa only [Labeling.topLabel, topFace, Fin.val_cast, pairSectionProfile,
        dite_eq_left hY] using hv
    · have hcard : Y.val.card = 1 := by
        have := (mem_completeFaces 2 Y.val).mp Y.property
        omega
      have haY : a Y.val.card = 1 := by rw [hcard, ha1]
      apply Fin.ext
      have hl := (P.label Y (LocalVertices.restrict hYX x)).isLt
      have hr := (pairSectionProfile ha1 χ Y).isLt
      have hl' := hl.trans_le haY.le
      have hr' := hr.trans_le haY.le
      omega

variable (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
  (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))

omit [∀ i, Nonempty (V i)] in
/-- Coherent global pair sections have exactly the actual polyads of the
uncompressed reduced partition. -/
theorem pairFacePartition_cell_section (χ : Face 2 I → Fin (a 2)) (e : Face 3 I) :
    (P.pairFacePartition ha2 hsurj).cell e
      (fun i => χ (KGraph.faceTuple e.val e.property i)) =
        relation P (pairSectionProfile ha1 χ) e.val := by
  ext x
  rw [FacePartition.mem_cell_iff, mem_relation_pairSectionProfile]
  constructor
  · intro h X hX
    obtain ⟨i, rfl⟩ := KGraph.faceTuple_surjective e.val e.property (by decide) X hX
    exact h i
  · intro h i
    exact h (KGraph.faceTuple e.val e.property i)
      (KGraph.faceTuple_subset e.val e.property i)

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
/-- Every independent triple tuple extends to a global pair section. -/
theorem exists_pairSection_of_tuple (e : Face 3 I)
    (p : (P.pairFacePartition ha2 hsurj).Profile e) :
    ∃ χ : Face 2 I → Fin (a 2),
      ∀ i, χ (KGraph.faceTuple e.val e.property i) = p i := by
  let p' : Fin 3 → Fin (a 2) := fun i => p i
  let χ : Face 2 I → Fin (a 2) :=
    Function.extend (KGraph.faceTuple e.val e.property) p' (fun _ => ⟨0, ha2⟩)
  exact ⟨χ, fun i => (KGraph.faceTuple_injective e.val e.property).extend_apply p' _ i⟩

include ha1 in
omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
/-- Pair labels identify the entire local rank-two profile, including its
unique unary entries. -/
theorem pairFacePartition_profile_eq_iff (e : Face 3 I)
    (x y : LocalVertices V e.val) :
    (P.pairFacePartition ha2 hsurj).profile e x =
      (P.pairFacePartition ha2 hsurj).profile e y ↔
        ofAssignment (P.restrict e.val) x = ofAssignment (P.restrict e.val) y := by
  constructor
  · intro h
    apply (ofAssignment_restrict_eq_iff P e.val x y).mpr
    intro Y hY
    by_cases hcard : Y.val.card = 2
    · obtain ⟨i, hi⟩ := KGraph.faceTuple_surjective e.val e.property (by decide)
        ⟨Y.val, hcard⟩ hY
      have heq := congrFun h i
      change P.topLabel (KGraph.faceTuple e.val e.property i)
        (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) x) =
          P.topLabel (KGraph.faceTuple e.val e.property i)
            (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) y) at heq
      have transfer (Z : Face 2 I) (hZ : Z.val ⊆ e.val)
          (hZeq : Z = ⟨Y.val, hcard⟩)
          (hEq : P.topLabel Z (LocalVertices.restrict hZ x) =
            P.topLabel Z (LocalVertices.restrict hZ y)) :
          P.topLabel ⟨Y.val, hcard⟩ (LocalVertices.restrict hY x) =
            P.topLabel ⟨Y.val, hcard⟩ (LocalVertices.restrict hY y) := by
        cases hZeq
        exact hEq
      have heq' := transfer _ _ hi heq
      exact Fin.cast_injective (congrArg a hcard) heq'
    · have hcard1 : Y.val.card = 1 := by
        have := (mem_completeFaces 2 Y.val).mp Y.property
        omega
      have hleft := (P.label Y (LocalVertices.restrict hY x)).isLt
      have hright := (P.label Y (LocalVertices.restrict hY y)).isLt
      have haY : a Y.val.card = 1 := by rw [hcard1, ha1]
      have hleft' := hleft.trans_le haY.le
      have hright' := hright.trans_le haY.le
      apply Fin.ext
      omega
  · intro h
    funext i
    have heq := (ofAssignment_restrict_eq_iff P e.val x y).mp h
      (topFace (KGraph.faceTuple e.val e.property i))
      (KGraph.faceTuple_subset e.val e.property i)
    exact congrArg (Fin.cast (congrArg a (KGraph.faceTuple e.val e.property i).property)) heq

include ha1 in
omit [∀ i, Nonempty (V i)] in
/-- The actual cell containing an assignment is exactly its original
complete hierarchy-profile fibre. -/
theorem pairFacePartition_cell_eq_fiber (e : Face 3 I) (x : LocalVertices V e.val) :
    (P.pairFacePartition ha2 hsurj).cell e
      ((P.pairFacePartition ha2 hsurj).profile e x) =
        fiber (P.restrict e.val) (ofAssignment (P.restrict e.val) x) := by
  ext y
  rw [FacePartition.mem_cell, mem_fiber]
  exact pairFacePartition_profile_eq_iff P ha1 ha2 hsurj e y x

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
/-- Every constituent has exactly the expected three independent pair labels. -/
theorem pairFacePartition_profile_card (e : Face 3 I) :
    Fintype.card ((P.pairFacePartition ha2 hsurj).Profile e) = a 2 ^ 3 := by
  rw [FacePartition.profile_card]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

include ha1 in
/-- The complete balance estimate gives both sides of every actual
polyad volume, including independently specified tuples. -/
theorem BalancedProfiles.pairFacePartition_cell_bounds {σ : ℝ}
    (hb : BalancedProfiles P σ) {n : ℕ}
    (hsize : ∀ i, Fintype.card (V i) = n) (e : Face 3 I)
    (p : (P.pairFacePartition ha2 hsurj).Profile e) :
    (1 - σ) * ((n : ℝ) ^ 3 / (a 2 : ℝ) ^ 3) ≤
        ((P.pairFacePartition ha2 hsurj).cell e p).card ∧
      (((P.pairFacePartition ha2 hsurj).cell e p).card : ℝ) ≤
        (1 + σ) * ((n : ℝ) ^ 3 / (a 2 : ℝ) ^ 3) := by
  obtain ⟨χ, hχ⟩ := exists_pairSection_of_tuple P ha2 hsurj e p
  have hp : p = fun i => χ (KGraph.faceTuple e.val e.property i) :=
    funext (fun i => (hχ i).symm)
  rw [hp, pairFacePartition_cell_section P ha1 ha2 hsurj χ e,
    ← fiber_restrict_eq_relation]
  simpa only [e.property, show Nat.choose 3 2 = 3 by decide] using
    hb.rankTwo_local_fiber_bounds ha1 ha2 hsize e.val
      (restrictProfile (pairSectionProfile ha1 χ) e.val)

end SingletonTransfer.Regularity.ComplexPartition
