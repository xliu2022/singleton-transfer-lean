module

public import SingletonTransfer.Regularity.ComplexRefinement
public import SingletonTransfer.Regularity.FaceRefinement

/-!
# Encoding complete lower profiles as face labels

Each codimension-one face receives the complete hierarchy profile induced
by its actual vertices. Compressing the attained profiles gives a genuine
face partition whose label bound depends only on the prescribed alphabets.
Any refinement of this partition continues to remember every lower label.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

namespace ComplexPartition

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s k : ℕ} {a : ℕ → ℕ}

/-- Equality of local complete profiles is equality of every ambient label
whose index face lies in the local index set. -/
theorem ofAssignment_restrict_eq_iff (P : Labeling V s a) (X : Finset I)
    (x y : LocalVertices V X) :
    ofAssignment (P.restrict X) x = ofAssignment (P.restrict X) y ↔
      ∀ Y : ↥(completeFaces (I := I) s), ∀ hYX : Y.val ⊆ X,
        P.label Y (LocalVertices.restrict hYX x) =
          P.label Y (LocalVertices.restrict hYX y) := by
  constructor
  · intro h Y hYX
    obtain ⟨Z, rfl⟩ := (exists_liftFace_iff X Y).mpr hYX
    have hZ := congrFun h Z
    change Fin.cast (congrArg a (card_liftFace X Z)) (P.label (liftFace X Z)
      (liftLocal X Z (LocalVertices.globalRestrict x Z.val))) =
      Fin.cast (congrArg a (card_liftFace X Z)) (P.label (liftFace X Z)
        (liftLocal X Z (LocalVertices.globalRestrict y Z.val))) at hZ
    rw [liftLocal_globalRestrict, liftLocal_globalRestrict] at hZ
    exact Fin.cast_injective _ hZ
  · intro h
    funext Y
    change Fin.cast (congrArg a (card_liftFace X Y)) (P.label (liftFace X Y)
      (liftLocal X Y (LocalVertices.globalRestrict x Y.val))) =
      Fin.cast (congrArg a (card_liftFace X Y)) (P.label (liftFace X Y)
        (liftLocal X Y (LocalVertices.globalRestrict y Y.val)))
    rw [liftLocal_globalRestrict, liftLocal_globalRestrict,
      h (liftFace X Y) (liftFace_subset X Y)]

def realizedProfileCount [∀ i, Fintype (V i)] (P : Labeling V s a) : ℕ :=
  Fintype.card (Set.range (ofAssignment P))

def compressedProfile [∀ i, Fintype (V i)] (P : Labeling V s a) :
    (∀ i, V i) → Fin (realizedProfileCount P) :=
  Fintype.equivFin (Set.range (ofAssignment P)) ∘ Set.rangeFactorization (ofAssignment P)

theorem compressedProfile_surjective [∀ i, Fintype (V i)]
    (P : Labeling V s a) : Function.Surjective (compressedProfile P) :=
  (Fintype.equivFin _).surjective.comp Set.rangeFactorization_surjective

private theorem compressedProfile_eq_iff [∀ i, Fintype (V i)]
    (P : Labeling V s a) (x y : ∀ i, V i) :
    compressedProfile P x = compressedProfile P y ↔ ofAssignment P x = ofAssignment P y := by
  change (Fintype.equivFin _) (Set.rangeFactorization _ x) =
    (Fintype.equivFin _) (Set.rangeFactorization _ y) ↔ _
  rw [(Fintype.equivFin _).injective.eq_iff, Subtype.ext_iff]
  rfl

theorem realizedProfileCount_pos [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (P : Labeling V s a) : 0 < realizedProfileCount P :=
  Fintype.card_pos_iff.mpr ⟨⟨ofAssignment P (Classical.choice inferInstance),
    ⟨Classical.choice inferInstance, rfl⟩⟩⟩

private theorem card_range_ofAssignment_le [∀ i, Fintype (V i)]
    (P : Labeling V s a) :
    realizedProfileCount P ≤
      ∏ j ∈ Finset.Icc 1 s, a j ^ (Fintype.card I).choose j := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : Set.range (ofAssignment P) → Profile I s a) Subtype.val_injective
  rw [card_profile] at h
  exact h

private theorem card_range_ofAssignment_le_from_two [∀ i, Fintype (V i)]
    (P : Labeling V s a) (ha1 : a 1 = 1) :
    realizedProfileCount P ≤
      ∏ j ∈ Finset.Icc 2 s, a j ^ (Fintype.card I).choose j := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : Set.range (ofAssignment P) → Profile I s a) Subtype.val_injective
  rw [card_profile_from_two I s a ha1] at h
  exact h

variable [LinearOrder I] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- Encode exactly the attained complete local hierarchy profiles. -/
def Labeling.asFacePartition (P : Labeling V (k - 1) a) : FacePartition k I V where
  size X := realizedProfileCount (P.restrict X.val)
  size_pos X := realizedProfileCount_pos (P.restrict X.val)
  label X := compressedProfile (P.restrict X.val)
  label_surjective X := compressedProfile_surjective (P.restrict X.val)

/-- The compression identifies exactly equal complete local profiles. -/
theorem asFacePartition_label_eq_iff (P : Labeling V (k - 1) a)
    (X : Face (k - 1) I) (x y : LocalVertices V X.val) :
    P.asFacePartition.label X x = P.asFacePartition.label X y ↔
      ofAssignment (P.restrict X.val) x = ofAssignment (P.restrict X.val) y :=
  compressedProfile_eq_iff (P.restrict X.val) x y

/-- A uniform face-label bound independent of the cluster sizes and labels. -/
theorem asFacePartition_size_le (P : Labeling V (k - 1) a)
    (X : Face (k - 1) I) :
    P.asFacePartition.size X ≤ ∏ j ∈ Finset.Icc 1 (k - 1),
      a j ^ (k - 1).choose j := by
  have h := card_range_ofAssignment_le (P.restrict X.val)
  change P.asFacePartition.size X ≤ _ at h
  simpa only [Fintype.card_coe, X.property] using h

/-- Unary labels of size one can be omitted from the uniform bound. -/
theorem asFacePartition_size_le_from_two (P : Labeling V (k - 1) a)
    (ha1 : a 1 = 1) (X : Face (k - 1) I) :
    P.asFacePartition.size X ≤ ∏ j ∈ Finset.Icc 2 (k - 1),
      a j ^ (k - 1).choose j := by
  have h := card_range_ofAssignment_le_from_two (P.restrict X.val) ha1
  change P.asFacePartition.size X ≤ _ at h
  simpa only [Fintype.card_coe, X.property] using h

end ComplexPartition

namespace FacePartition

open ComplexPartition

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  {k : ℕ} {a : ℕ → ℕ}

/-- Every complete lower profile on a face is determined by its new label. -/
def CapturesHierarchy (Q : FacePartition k I V) (P : Labeling V (k - 1) a) : Prop :=
  ∀ X, (ofAssignment (P.restrict X.val)).FactorsThrough (Q.label X)

theorem CapturesHierarchy.refines {P : Labeling V (k - 1) a}
    {Q R : FacePartition k I V} (hQ : Q.CapturesHierarchy P) (hRQ : R.Refines Q) :
    R.CapturesHierarchy P := fun X _ _ h => hQ X (hRQ X h)

/-- Equal new labels retain any old label on a contained lower face. -/
theorem CapturesHierarchy.label_eq {P : Labeling V (k - 1) a}
    {Q : FacePartition k I V} (hQ : Q.CapturesHierarchy P)
    (X : Face (k - 1) I) (Y : ↥(completeFaces (I := I) (k - 1)))
    (hYX : Y.val ⊆ X.val) {x y : LocalVertices V X.val}
    (hxy : Q.label X x = Q.label X y) :
    P.label Y (LocalVertices.restrict hYX x) =
      P.label Y (LocalVertices.restrict hYX y) :=
  (ofAssignment_restrict_eq_iff P X.val x y).mp (hQ X hxy) Y hYX

omit [Fintype I] in
/-- Every proper subface of an edge is contained in one of its deletion faces. -/
theorem exists_faceTuple_containing (e : Face k I) (Y : Finset I)
    (hYe : Y ⊆ e.val) (hcard : Y.card < k) :
    ∃ i : Fin k, Y ⊆ (KGraph.faceTuple e.val e.property i).val := by
  let : DecidableEq I := LinearOrder.toDecidableEq
  obtain ⟨z, hze, hzY⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hcard.trans_eq e.property.symm)
  let i := (e.val.orderIsoOfFin e.property).symm ⟨z, hze⟩
  have hi : e.val.orderEmbOfFin e.property i = z := by
    change ((e.val.orderIsoOfFin e.property)
      ((e.val.orderIsoOfFin e.property).symm ⟨z, hze⟩)).val = z
    simp
  refine ⟨i, ?_⟩
  intro y hy
  change y ∈ e.val.erase (e.val.orderEmbOfFin e.property i)
  apply Finset.mem_erase.mpr
  refine ⟨?_, hYe hy⟩
  intro hyi
  apply hzY
  have hyz : y = z := hyi.trans hi
  exact hyz ▸ hy

/-- A new polyad profile determines the full old local hierarchy profile. -/
theorem CapturesHierarchy.profile_factors {P : Labeling V (k - 1) a}
    {Q : FacePartition k I V} (hQ : Q.CapturesHierarchy P) (hk : 0 < k)
    (e : Face k I) :
    (ofAssignment (P.restrict e.val)).FactorsThrough (Q.profile e) := by
  intro x y hxy
  apply (ofAssignment_restrict_eq_iff P e.val x y).mpr
  intro Y hYe
  have hYcard := ((mem_completeFaces (k - 1) Y.val).mp Y.property).2
  obtain ⟨i, hYi⟩ := exists_faceTuple_containing e Y.val hYe (by omega)
  have h := hQ.label_eq (KGraph.faceTuple e.val e.property i) Y hYi
    (congrFun hxy i)
  simpa only [LocalVertices.restrict_restrict] using h

variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- The initial complete-profile encoding remembers the hierarchy exactly. -/
theorem asFacePartition_capturesHierarchy (P : Labeling V (k - 1) a) :
    P.asFacePartition.CapturesHierarchy P :=
  fun X x y h => (asFacePartition_label_eq_iff P X x y).mp h

/-- Any ordinary face refinement of the encoding still remembers all ranks. -/
theorem Refines.capturesHierarchy {P : Labeling V (k - 1) a}
    {Q : FacePartition k I V} (hQ : Q.Refines P.asFacePartition) :
    Q.CapturesHierarchy P := (asFacePartition_capturesHierarchy P).refines hQ

end FacePartition

end SingletonTransfer.Regularity
