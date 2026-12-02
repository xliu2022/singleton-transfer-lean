module

public import SingletonTransfer.Regularity.HierarchyFaceEncoding

/-!
# Absorbing face refinements into an actual hierarchy

A face partition remembering the old complete local profiles can replace
the top lower layer. Its labels inject into one common finite alphabet;
all smaller-rank labels are retained. On every top index edge the resulting
complete hierarchy fibers are exactly the face-partition polyads.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- Replace only the codimension-one alphabet by a common upper bound. -/
def absorbedAlphabet (a : ℕ → ℕ) (k t : ℕ) (j : ℕ) : ℕ :=
  if j = k - 1 then t else a j

@[simp] theorem absorbedAlphabet_top (a : ℕ → ℕ) (k t : ℕ) :
    absorbedAlphabet a k t (k - 1) = t := by
  simp only [absorbedAlphabet, ite_true]

theorem absorbedAlphabet_lower (a : ℕ → ℕ) (k t j : ℕ) (hj : j < k - 1) :
    absorbedAlphabet a k t j = a j :=
  ite_eq_right (Nat.ne_of_lt hj)

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  {k t : ℕ} {a : ℕ → ℕ}

/-- Use the new codimension-one labels and retain every smaller old label. -/
def Labeling.absorbFacePartition (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t) :
    Labeling V (k - 1) (absorbedAlphabet a k t) where
  label X x := if h : X.val.card = k - 1 then
    Fin.cast (by simp only [absorbedAlphabet, h, ite_true])
      (Fin.castLE (ht ⟨X.val, h⟩) (Q.label ⟨X.val, h⟩ x))
    else
      Fin.cast (by simp only [absorbedAlphabet, h, ite_false]) (P.label X x)

/-- Smaller actual labels retain their values exactly, with only an alphabet cast. -/
theorem label_absorbFacePartition_lower (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (X : ↥(completeFaces (I := I) (k - 1))) (hX : X.val.card < k - 1)
    (x : LocalVertices V X.val) :
    (P.absorbFacePartition Q ht).label X x =
      Fin.cast (absorbedAlphabet_lower a k t X.val.card hX).symm (P.label X x) := by
  dsimp only [Labeling.absorbFacePartition]
  split
  · rename_i h
    omega
  · rfl

/-- At the replaced rank the actual new face label is used injectively. -/
theorem label_absorbFacePartition_top (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (X : ↥(completeFaces (I := I) (k - 1))) (hX : X.val.card = k - 1)
    (x : LocalVertices V X.val) :
    (P.absorbFacePartition Q ht).label X x =
      Fin.cast (by simp only [absorbedAlphabet, hX, ite_true])
        (Fin.castLE (ht ⟨X.val, hX⟩) (Q.label ⟨X.val, hX⟩ x)) := by
  dsimp only [Labeling.absorbFacePartition]
  split
  · rfl
  · rename_i h
    exact (h hX).elim

/-- Equality of replaced top labels is exactly equality of the face labels. -/
theorem label_absorbFacePartition_top_eq_iff (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (X : ↥(completeFaces (I := I) (k - 1))) (hX : X.val.card = k - 1)
    (x y : LocalVertices V X.val) :
    (P.absorbFacePartition Q ht).label X x =
        (P.absorbFacePartition Q ht).label X y ↔
      Q.label ⟨X.val, hX⟩ x = Q.label ⟨X.val, hX⟩ y := by
  rw [label_absorbFacePartition_top P Q ht X hX x,
    label_absorbFacePartition_top P Q ht X hX y, Fin.ext_iff, Fin.ext_iff]
  rfl

/-- Absorbing a capturing face partition refines the entire old hierarchy. -/
theorem absorbFacePartition_refines (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (hQ : Q.CapturesHierarchy P) : (P.absorbFacePartition Q ht).Refines P := by
  intro X x y hxy
  by_cases hX : X.val.card = k - 1
  · have h := hQ.label_eq ⟨X.val, hX⟩ X (Finset.Subset.refl _)
      ((label_absorbFacePartition_top_eq_iff P Q ht X hX x y).mp hxy)
    simpa only [LocalVertices.restrict_refl] using h
  · have hlt : X.val.card < k - 1 := by
      have hle := ((mem_completeFaces (k - 1) X.val).mp X.property).2
      omega
    rw [label_absorbFacePartition_lower P Q ht X hlt x,
      label_absorbFacePartition_lower P Q ht X hlt y] at hxy
    exact Fin.cast_injective _ hxy

/-- Refining the replacement face partition refines the absorbed hierarchy,
even when different common upper bounds are used for its alphabets. -/
theorem absorbFacePartition_refines_absorbFacePartition {u : ℕ}
    (P : Labeling V (k - 1) a) (Q R : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hu : ∀ X, R.size X ≤ u) (hRQ : R.Refines Q) :
    (P.absorbFacePartition R hu).Refines (P.absorbFacePartition Q ht) := by
  intro X x y hxy
  by_cases hX : X.val.card = k - 1
  · apply (label_absorbFacePartition_top_eq_iff P Q ht X hX x y).mpr
    exact hRQ ⟨X.val, hX⟩
      ((label_absorbFacePartition_top_eq_iff P R hu X hX x y).mp hxy)
  · have hlt : X.val.card < k - 1 := by
      have hle := ((mem_completeFaces (k - 1) X.val).mp X.property).2
      omega
    rw [label_absorbFacePartition_lower P R hu X hlt x,
      label_absorbFacePartition_lower P R hu X hlt y] at hxy
    rw [label_absorbFacePartition_lower P Q ht X hlt x,
      label_absorbFacePartition_lower P Q ht X hlt y]
    exact congrArg _ (Fin.cast_injective _ hxy)

/-- On a replaced face, its complete absorbed profile and its face-partition
label determine exactly the same actual assignments. -/
theorem ofAssignment_absorbFacePartition_face_eq_iff (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k) (X : Face (k - 1) I)
    (x y : LocalVertices V X.val) :
    ofAssignment ((P.absorbFacePartition Q ht).restrict X.val) x =
        ofAssignment ((P.absorbFacePartition Q ht).restrict X.val) y ↔
      Q.label X x = Q.label X y := by
  let Z : ↥(completeFaces (I := I) (k - 1)) :=
    ⟨X.val, (mem_completeFaces (k - 1) X.val).mpr
      ⟨by rw [X.property]; omega, X.property.le⟩⟩
  constructor
  · intro hxy
    have h := (ofAssignment_restrict_eq_iff (P.absorbFacePartition Q ht)
      X.val x y).mp hxy Z (Finset.Subset.refl _)
    exact (label_absorbFacePartition_top_eq_iff P Q ht Z X.property x y).mp h
  · intro hxy
    apply (ofAssignment_restrict_eq_iff (P.absorbFacePartition Q ht) X.val x y).mpr
    intro Y hYX
    by_cases hY : Y.val.card = k - 1
    · have hYZ : Y = Z := Subtype.ext
        (Finset.eq_of_subset_of_card_le hYX (by rw [hY, X.property]))
      subst Y
      exact (label_absorbFacePartition_top_eq_iff P Q ht Z X.property x y).mpr hxy
    · have hlt : Y.val.card < k - 1 := by
        have hle := ((mem_completeFaces (k - 1) Y.val).mp Y.property).2
        omega
      rw [label_absorbFacePartition_lower P Q ht Y hlt,
        label_absorbFacePartition_lower P Q ht Y hlt]
      exact congrArg _ ((ofAssignment_restrict_eq_iff P X.val x y).mp
        (hQ X hxy) Y hYX)

/-- The absorbed complete profiles and actual polyad profiles have identical fibers. -/
theorem ofAssignment_absorbFacePartition_eq_iff (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k) (e : Face k I)
    (x y : LocalVertices V e.val) :
    ofAssignment ((P.absorbFacePartition Q ht).restrict e.val) x =
        ofAssignment ((P.absorbFacePartition Q ht).restrict e.val) y ↔
      Q.profile e x = Q.profile e y := by
  constructor
  · intro hxy
    funext i
    let Y := KGraph.faceTuple e.val e.property i
    let X : ↥(completeFaces (I := I) (k - 1)) :=
      ⟨Y.val, (mem_completeFaces (k - 1) Y.val).mpr
        ⟨by rw [Y.property]; omega, Y.property.le⟩⟩
    have h := (ofAssignment_restrict_eq_iff (P.absorbFacePartition Q ht)
      e.val x y).mp hxy X (KGraph.faceTuple_subset e.val e.property i)
    exact (label_absorbFacePartition_top_eq_iff P Q ht X Y.property _ _).mp h
  · intro hxy
    apply (ofAssignment_restrict_eq_iff (P.absorbFacePartition Q ht) e.val x y).mpr
    intro X hXe
    by_cases hX : X.val.card = k - 1
    · apply (label_absorbFacePartition_top_eq_iff P Q ht X hX _ _).mpr
      obtain ⟨i, hi⟩ := KGraph.faceTuple_surjective e.val e.property (by omega)
        ⟨X.val, hX⟩ hXe
      have h := congrFun hxy i
      change Q.label (KGraph.faceTuple e.val e.property i)
        (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) x) =
        Q.label (KGraph.faceTuple e.val e.property i)
          (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) y) at h
      have hf : ∀ (Y : Face (k - 1) I) (hYe : Y.val ⊆ e.val),
          Q.label Y (LocalVertices.restrict hYe x) =
            Q.label Y (LocalVertices.restrict hYe y) →
          Y = ⟨X.val, hX⟩ →
          Q.label ⟨X.val, hX⟩ (LocalVertices.restrict hXe x) =
            Q.label ⟨X.val, hX⟩ (LocalVertices.restrict hXe y) := by
        intro Y hYe hY heq
        cases heq
        exact hY
      exact hf _ _ h hi
    · have hlt : X.val.card < k - 1 := by
        have hle := ((mem_completeFaces (k - 1) X.val).mp X.property).2
        omega
      rw [label_absorbFacePartition_lower P Q ht X hlt,
        label_absorbFacePartition_lower P Q ht X hlt]
      apply congrArg (Fin.cast (absorbedAlphabet_lower a k t X.val.card hlt).symm)
      exact (ofAssignment_restrict_eq_iff P e.val x y).mp
        (hQ.profile_factors (by omega) e hxy) X hXe

/-- On smaller index sets the actual complete-profile equivalence relation
is unchanged, even though the ambient top alphabet has been replaced. -/
theorem ofAssignment_absorbFacePartition_lower_eq_iff (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (X : Finset I) (hX : X.card < k - 1) (x y : LocalVertices V X) :
    ofAssignment ((P.absorbFacePartition Q ht).restrict X) x =
        ofAssignment ((P.absorbFacePartition Q ht).restrict X) y ↔
      ofAssignment (P.restrict X) x = ofAssignment (P.restrict X) y := by
  rw [ofAssignment_restrict_eq_iff, ofAssignment_restrict_eq_iff]
  apply forall_congr'
  intro Y
  apply forall_congr'
  intro hYX
  have hY := (Finset.card_le_card hYX).trans_lt hX
  rw [label_absorbFacePartition_lower P Q ht Y hY,
    label_absorbFacePartition_lower P Q ht Y hY]
  exact (Fin.cast_injective _).eq_iff

variable [∀ i, Fintype (V i)]

/-- The complete hierarchy fiber containing an actual tuple is its exact polyad. -/
theorem fiber_absorbFacePartition_eq_cell (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k) (e : Face k I)
    (x : LocalVertices V e.val) :
    fiber ((P.absorbFacePartition Q ht).restrict e.val)
        (ofAssignment ((P.absorbFacePartition Q ht).restrict e.val) x) =
      Q.cell e (Q.profile e x) := by
  ext y
  rw [mem_fiber, FacePartition.mem_cell]
  exact ofAssignment_absorbFacePartition_eq_iff P Q ht hQ hk e y x

/-- Every nonempty independent absorbed profile cell is exactly one polyad. -/
theorem exists_cell_eq_fiber_absorbFacePartition (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k) (e : Face k I)
    (p : Profile e.val (k - 1) (absorbedAlphabet a k t))
    (hp : (fiber ((P.absorbFacePartition Q ht).restrict e.val) p).Nonempty) :
    ∃ q : Q.Profile e, fiber ((P.absorbFacePartition Q ht).restrict e.val) p =
      Q.cell e q := by
  obtain ⟨x, hx⟩ := hp
  rw [mem_fiber] at hx
  exact ⟨Q.profile e x, hx ▸ fiber_absorbFacePartition_eq_cell P Q ht hQ hk e x⟩

/-- Every nonempty polyad is exactly one absorbed independent profile cell. -/
theorem exists_fiber_absorbFacePartition_eq_cell (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k) (e : Face k I)
    (q : Q.Profile e) (hq : (Q.cell e q).Nonempty) :
    ∃ p : Profile e.val (k - 1) (absorbedAlphabet a k t),
      fiber ((P.absorbFacePartition Q ht).restrict e.val) p = Q.cell e q := by
  obtain ⟨x, hx⟩ := hq
  rw [FacePartition.mem_cell] at hx
  refine ⟨ofAssignment ((P.absorbFacePartition Q ht).restrict e.val) x, ?_⟩
  rw [fiber_absorbFacePartition_eq_cell P Q ht hQ hk e x, hx]

/-- Every actual lower complete-profile cell is retained exactly. -/
theorem fiber_absorbFacePartition_lower (P : Labeling V (k - 1) a)
    (Q : FacePartition k I V) (ht : ∀ X, Q.size X ≤ t)
    (X : Finset I) (hX : X.card < k - 1) (x : LocalVertices V X) :
    fiber ((P.absorbFacePartition Q ht).restrict X)
        (ofAssignment ((P.absorbFacePartition Q ht).restrict X) x) =
      fiber (P.restrict X) (ofAssignment (P.restrict X) x) := by
  ext y
  rw [mem_fiber, mem_fiber]
  exact ofAssignment_absorbFacePartition_lower_eq_iff P Q ht X hX y x

end SingletonTransfer.Regularity.ComplexPartition
