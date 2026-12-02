module

public import SingletonTransfer.Regularity.FacePartition
public import Mathlib.Logic.Equiv.Prod

/-!
# Slicing actual crossing assignments

Fixing the vertices outside an index set leaves an actual finite fiber on
that set. Splitting assignments is a bijection, so all fiber counts sum
exactly to the original count, including empty vertex classes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {V : I → Type v}

/-- Restriction of a global cluster assignment. -/
def globalRestrict (a : ∀ i, V i) (X : Finset I) : LocalVertices V X :=
  fun i => a i.val

@[simp] theorem globalRestrict_apply (a : ∀ i, V i) (X : Finset I) (i : X) :
    globalRestrict a X i = a i.val := rfl

@[simp] theorem restrict_globalRestrict (a : ∀ i, V i) {X Y : Finset I}
    (hXY : X ⊆ Y) : restrict hXY (globalRestrict a Y) = globalRestrict a X := rfl

variable [DecidableEq I] [Fintype I]

/-- Join the choices inside and outside an index set. -/
def joinGlobal (X : Finset I) (a : LocalVertices V X)
    (b : LocalVertices V (Finset.univ \ X)) : ∀ i, V i :=
  fun i => if hi : i ∈ X then a ⟨i, hi⟩
    else b ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩

@[simp] theorem globalRestrict_joinGlobal_left (X : Finset I)
    (a : LocalVertices V X) (b : LocalVertices V (Finset.univ \ X)) :
    globalRestrict (joinGlobal X a b) X = a := by
  funext i
  simp [globalRestrict, joinGlobal, i.property]

@[simp] theorem globalRestrict_joinGlobal_right (X : Finset I)
    (a : LocalVertices V X) (b : LocalVertices V (Finset.univ \ X)) :
    globalRestrict (joinGlobal X a b) (Finset.univ \ X) = b := by
  funext i
  simp [globalRestrict, joinGlobal, (Finset.mem_sdiff.mp i.property).2]

@[simp] theorem joinGlobal_globalRestrict (X : Finset I) (a : ∀ i, V i) :
    joinGlobal X (globalRestrict a X) (globalRestrict a (Finset.univ \ X)) = a := by
  funext i
  by_cases hi : i ∈ X <;> simp [joinGlobal, globalRestrict, hi]

theorem globalRestrict_joinGlobal_of_subset {X Y : Finset I} (hYX : Y ⊆ X)
    (a : LocalVertices V X) (b : LocalVertices V (Finset.univ \ X)) :
    globalRestrict (joinGlobal X a b) Y = restrict hYX a := by
  funext i
  simp [globalRestrict, joinGlobal, restrict, hYX i.property]

/-- Splitting inside and outside choices is an actual bijection. -/
def splitGlobalEquiv (X : Finset I) :
    (∀ i, V i) ≃ LocalVertices V X × LocalVertices V (Finset.univ \ X) where
  toFun a := (globalRestrict a X, globalRestrict a (Finset.univ \ X))
  invFun p := joinGlobal X p.1 p.2
  left_inv := joinGlobal_globalRestrict X
  right_inv p := by simp

variable [∀ i, Fintype (V i)]

theorem card_global_eq_mul (X : Finset I) :
    Fintype.card (∀ i, V i) =
      Fintype.card (LocalVertices V X) *
        Fintype.card (LocalVertices V (Finset.univ \ X)) := by
  rw [Fintype.card_congr (splitGlobalEquiv (V := V) X), Fintype.card_prod]

/-- The actual choices inside `X` that extend the fixed outside choice into `A`. -/
def fiber (A : Finset (∀ i, V i)) (X : Finset I)
    (b : LocalVertices V (Finset.univ \ X)) : Finset (LocalVertices V X) := by
  classical
  exact Finset.univ.filter fun a => joinGlobal X a b ∈ A

@[simp] theorem mem_fiber (A : Finset (∀ i, V i)) (X : Finset I)
    (b : LocalVertices V (Finset.univ \ X)) (a : LocalVertices V X) :
    a ∈ fiber A X b ↔ joinGlobal X a b ∈ A := by
  classical
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem fiber_univ (X : Finset I) (b : LocalVertices V (Finset.univ \ X)) :
    fiber (Finset.univ : Finset (∀ i, V i)) X b = Finset.univ := by
  classical
  ext a
  simp

@[simp] theorem fiber_empty (X : Finset I) (b : LocalVertices V (Finset.univ \ X)) :
    fiber (∅ : Finset (∀ i, V i)) X b = ∅ := by
  classical
  ext a
  simp

theorem fiber_mono {A B : Finset (∀ i, V i)} (hAB : A ⊆ B)
    (X : Finset I) (b : LocalVertices V (Finset.univ \ X)) :
    fiber A X b ⊆ fiber B X b := by
  intro a ha
  exact (mem_fiber B X b a).mpr (hAB ((mem_fiber A X b a).mp ha))

theorem fiber_inter (A B : Finset (∀ i, V i))
    (X : Finset I) (b : LocalVertices V (Finset.univ \ X)) :
    fiber (A ∩ B) X b = fiber A X b ∩ fiber B X b := by
  classical
  ext a
  simp only [mem_fiber, Finset.mem_inter]

theorem card_fiber_eq_card_filter (A : Finset (∀ i, V i)) (X : Finset I)
    (b : LocalVertices V (Finset.univ \ X)) :
    (fiber A X b).card =
      (A.filter fun a => globalRestrict a (Finset.univ \ X) = b).card := by
  classical
  apply Finset.card_bij (fun a _ => joinGlobal X a b)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨(mem_fiber A X b a).mp ha, by simp⟩
  · intro a _ a' _ heq
    have h := congrArg (fun g => globalRestrict g X) heq
    simpa using h
  · intro a ha
    obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha
    refine ⟨globalRestrict a X, ?_, ?_⟩
    · rw [mem_fiber, ← hab, joinGlobal_globalRestrict]
      exact haA
    · rw [← hab, joinGlobal_globalRestrict]

/-- Every full assignment is counted exactly once among the outside fibers. -/
theorem sum_card_fiber (A : Finset (∀ i, V i)) (X : Finset I) :
    ∑ b : LocalVertices V (Finset.univ \ X), (fiber A X b).card = A.card := by
  classical
  simp_rw [card_fiber_eq_card_filter]
  simpa only [Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter A Finset.univ
      (fun a => globalRestrict a (Finset.univ \ X))

theorem sum_cast_card_fiber (A : Finset (∀ i, V i)) (X : Finset I) :
    ∑ b : LocalVertices V (Finset.univ \ X), ((fiber A X b).card : ℝ) = A.card := by
  exact_mod_cast sum_card_fiber A X

/-- Actual global assignments satisfying the specified finite face relations. -/
def globalDomain (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) : Finset (∀ i, V i) := by
  classical
  exact Finset.univ.filter fun a => ∀ Y ∈ H, globalRestrict a Y ∈ R Y

@[simp] theorem mem_globalDomain (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (a : ∀ i, V i) :
    a ∈ globalDomain R H ↔ ∀ Y ∈ H, globalRestrict a Y ∈ R Y := by
  classical
  simp only [globalDomain, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem globalDomain_empty (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) :
    globalDomain R ∅ = Finset.univ := by
  classical
  ext a
  simp

theorem globalDomain_mono (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    {H J : Finset (Finset I)} (hHJ : H ⊆ J) : globalDomain R J ⊆ globalDomain R H := by
  intro a ha
  exact (mem_globalDomain R H a).mpr fun Y hY => (mem_globalDomain R J a).mp ha Y (hHJ hY)

theorem globalDomain_insert (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I) :
    globalDomain R (insert X H) = globalDomain R {X} ∩ globalDomain R H := by
  classical
  ext a
  simp

theorem fiber_globalDomain_insert (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I) (b : LocalVertices V (Finset.univ \ X)) :
    fiber (globalDomain R (insert X H)) X b = R X ∩ fiber (globalDomain R H) X b := by
  classical
  ext a
  simp

theorem fiber_globalDomain_restrict_mem
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I))
    {X Y : Finset I} (hY : Y ∈ H) (hYX : Y ⊆ X)
    (b : LocalVertices V (Finset.univ \ X))
    {a : LocalVertices V X} (ha : a ∈ fiber (globalDomain R H) X b) :
    restrict hYX a ∈ R Y := by
  have h := (mem_globalDomain R H _).mp ((mem_fiber _ X b a).mp ha) Y hY
  rwa [globalRestrict_joinGlobal_of_subset hYX] at h

end SingletonTransfer.Regularity.LocalVertices
