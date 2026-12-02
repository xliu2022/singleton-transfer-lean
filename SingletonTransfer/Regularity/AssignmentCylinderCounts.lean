module

public import SingletonTransfer.Regularity.AssignmentFibers
public import SingletonTransfer.Regularity.RegularityEdits

/-!
# Exact counts for assignment cylinders

A changed relation on one face affects exactly its cylinder of full
assignments. The number of affected assignments is the local edit count
times the number of outside choices. The same identity holds inside any
larger face, including empty vertex classes. Union bounds then propagate
actual relation edits to a whole finite complex.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.LocalVertices

open scoped BigOperators symmDiff

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I] {V : I → Type v}

/-- Join choices on a subface and its complement inside a larger face. -/
def joinLocal {X Y : Finset I} (_hYX : Y ⊆ X) (a : LocalVertices V Y)
    (b : LocalVertices V (X \ Y)) : LocalVertices V X :=
  fun i => if hi : i.val ∈ Y then a ⟨i.val, hi⟩
    else b ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩

@[simp] theorem restrict_joinLocal_left {X Y : Finset I} (hYX : Y ⊆ X)
    (a : LocalVertices V Y) (b : LocalVertices V (X \ Y)) :
    restrict hYX (joinLocal hYX a b) = a := by
  funext i
  simp [restrict, joinLocal, i.property]

@[simp] theorem restrict_joinLocal_right {X Y : Finset I} (hYX : Y ⊆ X)
    (a : LocalVertices V Y) (b : LocalVertices V (X \ Y)) :
    restrict Finset.sdiff_subset (joinLocal hYX a b) = b := by
  funext i
  simp [restrict, joinLocal, (Finset.mem_sdiff.mp i.property).2]

@[simp] theorem joinLocal_restrict {X Y : Finset I} (hYX : Y ⊆ X)
    (a : LocalVertices V X) :
    joinLocal hYX (restrict hYX a) (restrict Finset.sdiff_subset a) = a := by
  funext i
  by_cases hi : i.val ∈ Y <;> simp [joinLocal, restrict, hi]

/-- Splitting a local assignment into the subface and its remaining coordinates. -/
def splitLocalEquiv {X Y : Finset I} (hYX : Y ⊆ X) :
    LocalVertices V X ≃ LocalVertices V Y × LocalVertices V (X \ Y) where
  toFun a := (restrict hYX a, restrict Finset.sdiff_subset a)
  invFun p := joinLocal hYX p.1 p.2
  left_inv := joinLocal_restrict hYX
  right_inv p := by simp

variable [∀ i, Fintype (V i)]

theorem card_local_eq_mul {X Y : Finset I} (hYX : Y ⊆ X) :
    Fintype.card (LocalVertices V X) =
      Fintype.card (LocalVertices V Y) * Fintype.card (LocalVertices V (X \ Y)) := by
  rw [Fintype.card_congr (splitLocalEquiv (V := V) hYX), Fintype.card_prod]

/-- The assignments on `X` whose restriction belongs to `A`; empty if `Y ⊄ X`. -/
def localCylinder (X Y : Finset I) (A : Finset (LocalVertices V Y)) :
    Finset (LocalVertices V X) :=
  Finset.univ.filter fun x => ∃ hYX : Y ⊆ X, restrict hYX x ∈ A

@[simp] theorem mem_localCylinder (X Y : Finset I)
    (A : Finset (LocalVertices V Y)) (x : LocalVertices V X) :
    x ∈ localCylinder X Y A ↔ ∃ hYX : Y ⊆ X, restrict hYX x ∈ A := by
  simp only [localCylinder, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_localCylinder_of_subset {X Y : Finset I} (hYX : Y ⊆ X)
    (A : Finset (LocalVertices V Y)) (x : LocalVertices V X) :
    x ∈ localCylinder X Y A ↔ restrict hYX x ∈ A := by
  rw [mem_localCylinder]
  exact ⟨fun h => h.choose_spec, fun h => ⟨hYX, h⟩⟩

theorem card_localCylinder {X Y : Finset I} (hYX : Y ⊆ X)
    (A : Finset (LocalVertices V Y)) :
    (localCylinder X Y A).card =
      A.card * Fintype.card (LocalVertices V (X \ Y)) := by
  classical
  rw [← Finset.card_univ (α := LocalVertices V (X \ Y)), ← Finset.card_product]
  apply Finset.card_bij (fun x _ => (splitLocalEquiv hYX) x)
  · intro x hx
    exact Finset.mem_product.mpr
      ⟨(mem_localCylinder_of_subset hYX A x).mp hx, Finset.mem_univ _⟩
  · intro x _ y _ hxy
    exact (splitLocalEquiv hYX).injective hxy
  · intro p hp
    refine ⟨joinLocal hYX p.1 p.2, ?_, ?_⟩
    · rw [mem_localCylinder_of_subset hYX, restrict_joinLocal_left]
      exact (Finset.mem_product.mp hp).1
    · exact (splitLocalEquiv hYX).apply_symm_apply p

/-- A local relative edit budget has the same proportion in every larger face. -/
theorem localCylinder_edit_bound {X Y : Finset I} (hYX : Y ⊆ X)
    (A : Finset (LocalVertices V Y)) {η : ℝ}
    (h : (A.card : ℝ) ≤ η * Fintype.card (LocalVertices V Y)) :
    ((localCylinder X Y A).card : ℝ) ≤ η * Fintype.card (LocalVertices V X) := by
  rw [card_localCylinder hYX, card_local_eq_mul (V := V) hYX, Nat.cast_mul,
    Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

variable [Fintype I]

/-- All global assignments extending one of the specified local assignments. -/
def globalCylinder (X : Finset I) (A : Finset (LocalVertices V X)) :
    Finset (∀ i, V i) :=
  Finset.univ.filter fun x => globalRestrict x X ∈ A

@[simp] theorem mem_globalCylinder (X : Finset I)
    (A : Finset (LocalVertices V X)) (x : ∀ i, V i) :
    x ∈ globalCylinder X A ↔ globalRestrict x X ∈ A := by
  simp only [globalCylinder, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem fiber_globalCylinder (X : Finset I)
    (A : Finset (LocalVertices V X)) (b : LocalVertices V (Finset.univ \ X)) :
    fiber (globalCylinder X A) X b = A := by
  ext x
  simp only [mem_fiber, mem_globalCylinder, globalRestrict_joinGlobal_left]

theorem card_globalCylinder (X : Finset I) (A : Finset (LocalVertices V X)) :
    (globalCylinder X A).card =
      A.card * Fintype.card (LocalVertices V (Finset.univ \ X)) := by
  rw [← sum_card_fiber (globalCylinder X A) X]
  simp only [fiber_globalCylinder, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

theorem globalCylinder_edit_bound (X : Finset I) (A : Finset (LocalVertices V X))
    {η : ℝ} (h : (A.card : ℝ) ≤ η * Fintype.card (LocalVertices V X)) :
    ((globalCylinder X A).card : ℝ) ≤ η * Fintype.card (∀ i, V i) := by
  rw [card_globalCylinder, card_global_eq_mul (V := V) X, Nat.cast_mul,
    Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

/-- Any changed complex assignment witnesses a change on one of its actual faces. -/
theorem globalDomain_symmDiff_subset_biUnion
    (R S : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I)) :
    globalDomain R H ∆ globalDomain S H ⊆
      H.biUnion (fun Y => globalCylinder Y (R Y ∆ S Y)) := by
  classical
  intro x hx
  by_contra hnot
  have hsame (Y : Finset I) (hY : Y ∈ H) :
      globalRestrict x Y ∈ R Y ↔ globalRestrict x Y ∈ S Y := by
    have hlocal : globalRestrict x Y ∉ R Y ∆ S Y := by
      intro hm
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨Y, hY, (mem_globalCylinder Y _ x).mpr hm⟩
    constructor
    · intro hR
      by_contra hS
      exact hlocal (Finset.mem_symmDiff.mpr (Or.inl ⟨hR, hS⟩))
    · intro hS
      by_contra hR
      exact hlocal (Finset.mem_symmDiff.mpr (Or.inr ⟨hS, hR⟩))
  have hdom : x ∈ globalDomain R H ↔ x ∈ globalDomain S H := by
    simp only [mem_globalDomain]
    exact forall₂_congr fun Y hY => hsame Y hY
  rcases Finset.mem_symmDiff.mp hx with hx | hx
  · exact hx.2 (hdom.mp hx.1)
  · exact hx.2 (hdom.mpr hx.1)

theorem globalDomain_symmDiff_card_le
    (R S : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I)) :
    (globalDomain R H ∆ globalDomain S H).card ≤
      ∑ Y ∈ H, (R Y ∆ S Y).card *
        Fintype.card (LocalVertices V (Finset.univ \ Y)) := by
  classical
  calc
    _ ≤ (H.biUnion (fun Y => globalCylinder Y (R Y ∆ S Y))).card :=
      Finset.card_le_card (globalDomain_symmDiff_subset_biUnion R S H)
    _ ≤ ∑ Y ∈ H, (globalCylinder Y (R Y ∆ S Y)).card := Finset.card_biUnion_le
    _ = _ := by simp only [card_globalCylinder]

/-- Relative face-edit budgets add, without assuming any nonempty vertex class. -/
theorem globalDomain_edit_bound
    (R S : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I))
    (η : Finset I → ℝ)
    (hedit : ∀ Y ∈ H, ((R Y ∆ S Y).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y)) :
    ((globalDomain R H ∆ globalDomain S H).card : ℝ) ≤
      (∑ Y ∈ H, η Y) * Fintype.card (∀ i, V i) := by
  classical
  have hsub : ((globalDomain R H ∆ globalDomain S H).card : ℝ) ≤
      (H.biUnion (fun Y => globalCylinder Y (R Y ∆ S Y))).card := by
    exact_mod_cast Finset.card_le_card (globalDomain_symmDiff_subset_biUnion R S H)
  have hunion : ((H.biUnion (fun Y => globalCylinder Y (R Y ∆ S Y))).card : ℝ) ≤
      ∑ Y ∈ H, ((globalCylinder Y (R Y ∆ S Y)).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := H)
      (t := fun Y => globalCylinder Y (R Y ∆ S Y)))
  calc
    _ ≤ ∑ Y ∈ H, ((globalCylinder Y (R Y ∆ S Y)).card : ℝ) := hsub.trans hunion
    _ ≤ ∑ Y ∈ H, η Y * Fintype.card (∀ i, V i) :=
      Finset.sum_le_sum fun Y hY => globalCylinder_edit_bound Y _ (hedit Y hY)
    _ = _ := (Finset.sum_mul ..).symm

end SingletonTransfer.Regularity.LocalVertices
