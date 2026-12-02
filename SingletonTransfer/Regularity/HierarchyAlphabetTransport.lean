module

public import SingletonTransfer.Regularity.BalancedProfileEdits
public import SingletonTransfer.Regularity.ApproxEquitableCells
public import SingletonTransfer.Regularity.RankEquitability
public import SingletonTransfer.Regularity.RankColourApproximation

/-!
# Changing unused future alphabet entries

If two alphabet functions agree through the current rank, the same actual
face labels form a hierarchy for either alphabet. The transport preserves
every label value, all actual relations and boundaries, regularity, exact
and approximate equitability, and global profile balance. No positivity or
realizability assumption is needed for this exact transport.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {r s : ℕ} {a b : ℕ → ℕ}

theorem alphabet_face_eq
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j)
    (X : ↥(completeFaces (I := I) s)) : a X.val.card = b X.val.card :=
  h X.val.card (Finset.mem_Icc.mpr ((mem_completeFaces s X.val).mp X.property))

/-- The exact profile equivalence keeps the natural-number value of every
face label. Only the type of its finite alphabet changes. -/
def profileAlphabetEquiv (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) :
    Profile I s a ≃ Profile I s b where
  toFun p X := Fin.cast (alphabet_face_eq h X) (p X)
  invFun p X := Fin.cast (alphabet_face_eq h X).symm (p X)
  left_inv p := by funext X; apply Fin.ext; rfl
  right_inv p := by funext X; apply Fin.ext; rfl

@[simp] theorem profileAlphabetEquiv_apply_val
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j)
    (p : Profile I s a) (X : ↥(completeFaces (I := I) s)) :
    ((profileAlphabetEquiv h p) X).val = (p X).val := rfl

/-- Reinterpret exactly the same face-label values in an alphabet which
agrees on all ranks currently present. -/
def Labeling.changeAlphabet (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) : Labeling V s b where
  label X x := Fin.cast (alphabet_face_eq h X) (P.label X x)

@[simp] theorem Labeling.label_changeAlphabet_val (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j)
    (X : ↥(completeFaces (I := I) s)) (x : LocalVertices V X.val) :
    ((P.changeAlphabet h).label X x).val = (P.label X x).val := rfl

@[simp] theorem ofAssignment_changeAlphabet (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) (x : ∀ i, V i) :
    ofAssignment (P.changeAlphabet h) x = profileAlphabetEquiv h (ofAssignment P x) := rfl

/-- Neither direction of actual refinement loses any old information. -/
theorem Labeling.changeAlphabet_refines (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) : (P.changeAlphabet h).Refines P := by
  intro X x y hxy
  exact Fin.cast_injective (alphabet_face_eq h X) hxy

theorem Labeling.refines_changeAlphabet (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) : P.Refines (P.changeAlphabet h) := by
  intro X x y hxy
  exact congrArg (Fin.cast (alphabet_face_eq h X)) hxy

/-- Truncation commutes with changing future alphabet entries. -/
theorem Labeling.changeAlphabet_truncate (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) (hrs : r ≤ s) :
    (P.changeAlphabet h).truncate hrs =
      (P.truncate hrs).changeAlphabet (fun j hj => h j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans hrs⟩)) := rfl

/-- Restriction to actual vertex classes commutes with the same transport. -/
theorem Labeling.changeAlphabet_restrict (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) (X : Finset I) :
    (P.changeAlphabet h).restrict X = (P.restrict X).changeAlphabet h := by
  apply congrArg Labeling.mk
  funext Y x
  apply Fin.ext
  rfl

theorem restrictProfile_changeAlphabet
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) (p : Profile I s a) (X : Finset I) :
    restrictProfile (profileAlphabetEquiv h p) X =
      profileAlphabetEquiv h (restrictProfile p X) := by
  funext Y
  apply Fin.ext
  rfl

/-- In particular the actual top labels are unchanged as natural numbers. -/
@[simp] theorem Labeling.topLabel_changeAlphabet_val (P : Labeling V (r + 1) a)
    (h : ∀ j ∈ Finset.Icc 1 (r + 1), a j = b j)
    (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    ((P.changeAlphabet h).topLabel e x).val = (P.topLabel e x).val := rfl

variable [∀ i, Fintype (V i)]

/-- Corresponding profiles have identical actual global fibres. -/
@[simp] theorem fiber_changeAlphabet (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) (p : Profile I s a) :
    fiber (P.changeAlphabet h) (profileAlphabetEquiv h p) = fiber P p := by
  ext x
  rw [mem_fiber, mem_fiber, ofAssignment_changeAlphabet]
  exact (profileAlphabetEquiv h).injective.eq_iff

/-- All actual local relations, including those above the current rank,
are exactly the same sets after the alphabet transport. -/
@[simp] theorem relation_changeAlphabet (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) (p : Profile I s a) (X : Finset I) :
    relation (P.changeAlphabet h) (profileAlphabetEquiv h p) X = relation P p X := by
  ext x
  rw [mem_relation, mem_relation]
  apply forall_congr'
  intro Y
  apply forall_congr'
  intro hYX
  exact (Fin.cast_injective (alphabet_face_eq h Y)).eq_iff

theorem lowerDomain_changeAlphabet (P : Labeling V s a)
    (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) (p : Profile I s a) (X : Finset I) :
    lowerDomain (relation (P.changeAlphabet h) (profileAlphabetEquiv h p)) X =
      lowerDomain (relation P p) X := by
  have hr := funext (relation_changeAlphabet P h p)
  rw [hr]

theorem BalancedProfiles.changeAlphabet {P : Labeling V s a} {σ : ℝ}
    (hP : BalancedProfiles P σ) (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) :
    BalancedProfiles (P.changeAlphabet h) σ := by
  intro p'
  obtain ⟨p, rfl⟩ := (profileAlphabetEquiv (I := I) h).surjective p'
  rw [fiber_changeAlphabet, ← Fintype.card_congr (profileAlphabetEquiv (I := I) h)]
  exact hP p

private theorem equitableTarget_finCast (N : ℕ) {m n : ℕ} (h : m = n) (c : Fin m) :
    equitableTarget N n (Fin.cast h c) = equitableTarget N m c := by
  subst n
  rfl

theorem EquitableCells.changeAlphabet {P : Labeling V s a}
    (hP : EquitableCells P) (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) :
    EquitableCells (P.changeAlphabet h) := by
  intro p'
  obtain ⟨p, rfl⟩ := (profileAlphabetEquiv (I := I) h).surjective p'
  intro X hX
  rw [relation_changeAlphabet, lowerDomain_changeAlphabet]
  change (relation P p X.val).card = equitableTarget
    (lowerDomain (relation P p) X.val).card _ (Fin.cast (alphabet_face_eq h X) (p X))
  rw [equitableTarget_finCast]
  exact hP p X hX

theorem ApproxEquitableCells.changeAlphabet {P : Labeling V s a} {δ : ℕ → ℝ}
    (hP : ApproxEquitableCells P δ) (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) :
    ApproxEquitableCells (P.changeAlphabet h) δ := by
  intro p'
  obtain ⟨p, rfl⟩ := (profileAlphabetEquiv (I := I) h).surjective p'
  intro X hX
  rw [relation_changeAlphabet, lowerDomain_changeAlphabet, ← alphabet_face_eq h X]
  exact hP p X hX

/-- The very same actual clique-union tests and densities retain their
regularity parameters under exact alphabet transport. -/
theorem RegularCells.changeAlphabet {P : Labeling V s a}
    {q : Finset I → ℕ} {δ : ℕ → ℝ}
    (hP : RegularCells P q δ) (h : ∀ j ∈ Finset.Icc 1 s, a j = b j) :
    RegularCells (P.changeAlphabet h) q δ := by
  intro p'
  obtain ⟨p, rfl⟩ := (profileAlphabetEquiv (I := I) h).surjective p'
  intro X hX hXs
  have hr := funext (relation_changeAlphabet P h p)
  rw [hr, ← h X.card (Finset.mem_Icc.mpr ⟨by omega, hXs⟩)]
  exact hP p X hX hXs

end SingletonTransfer.Regularity.ComplexPartition
