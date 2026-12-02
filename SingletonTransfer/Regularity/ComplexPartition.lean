module

public import SingletonTransfer.Regularity.CompleteComplexFaces

/-!
# Actual multilayer labels and complete profiles

A complete profile chooses one label on every nonempty index face up to
the prescribed rank. Actual vertex assignments determine such profiles.
Their fibers are a disjoint cover, including any unrealized profiles.
No equal-size or realizability assumption is part of this construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- An independent label choice on every face through rank `s`. -/
abbrev Profile (I : Type u) [Fintype I] (s : ℕ) (a : ℕ → ℕ) :=
  ∀ X : ↥(completeFaces (I := I) s), Fin (a X.val.card)

/-- Actual labels of the crossing assignments on each selected face. -/
structure Labeling {I : Type u} [Fintype I] (V : I → Type v)
    (s : ℕ) (a : ℕ → ℕ) where
  label : ∀ X : ↥(completeFaces (I := I) s),
    LocalVertices V X.val → Fin (a X.val.card)

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a : ℕ → ℕ}

/-- All labels actually induced by a global vertex assignment. -/
def ofAssignment (P : Labeling V s a) (x : ∀ i, V i) : Profile I s a :=
  fun X => P.label X (LocalVertices.globalRestrict x X.val)

@[simp] theorem ofAssignment_apply (P : Labeling V s a) (x : ∀ i, V i)
    (X : ↥(completeFaces (I := I) s)) :
    ofAssignment P x X = P.label X (LocalVertices.globalRestrict x X.val) := rfl

/-- The exact number of independent complete profiles, grouped by rank. -/
theorem card_profile (I : Type u) [Fintype I] (s : ℕ) (a : ℕ → ℕ) :
    Fintype.card (Profile I s a) =
      ∏ j ∈ Finset.Icc 1 s, a j ^ (Fintype.card I).choose j := by
  simp only [Profile, Fintype.card_pi, Fintype.card_fin]
  rw [Finset.prod_coe_sort (completeFaces (I := I) s) (fun X => a X.card)]
  have hmap : ∀ X ∈ completeFaces (I := I) s, X.card ∈ Finset.Icc 1 s := by
    intro X hX
    exact Finset.mem_Icc.mpr ((mem_completeFaces s X).mp hX)
  rw [← Finset.prod_fiberwise_of_maps_to' hmap a]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.prod_const, card_completeFaces_filter s j hj]

/-- A single unary label removes rank one from the profile count. -/
theorem card_profile_from_two (I : Type u) [Fintype I] (s : ℕ)
    (a : ℕ → ℕ) (ha : a 1 = 1) :
    Fintype.card (Profile I s a) =
      ∏ j ∈ Finset.Icc 2 s, a j ^ (Fintype.card I).choose j := by
  rw [card_profile]
  symm
  apply Finset.prod_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj hjnot
    have hj1 : j = 1 := by
      simp only [Finset.mem_Icc] at hj hjnot
      omega
    subst j
    simp [ha]

variable [∀ i, Fintype (V i)]

/-- The actual global assignments realizing a prescribed complete profile. -/
def fiber (P : Labeling V s a) (p : Profile I s a) : Finset (∀ i, V i) :=
  Finset.univ.filter fun x => ofAssignment P x = p

@[simp] theorem mem_fiber (P : Labeling V s a) (p : Profile I s a)
    (x : ∀ i, V i) : x ∈ fiber P p ↔ ofAssignment P x = p := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]

theorem fibers_disjoint (P : Labeling V s a) {p q : Profile I s a}
    (hpq : p ≠ q) : Disjoint (fiber P p) (fiber P q) := by
  apply Finset.disjoint_left.mpr
  intro x hxp hxq
  exact hpq (((mem_fiber P p x).mp hxp).symm.trans ((mem_fiber P q x).mp hxq))

theorem biUnion_fiber (P : Labeling V s a) :
    Finset.univ.biUnion (fiber P) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_fiber]
  exact ⟨fun _ => trivial, fun _ => ⟨ofAssignment P x, rfl⟩⟩

theorem existsUnique_fiber (P : Labeling V s a) (x : ∀ i, V i) :
    ∃! p : Profile I s a, x ∈ fiber P p := by
  refine ⟨ofAssignment P x, (mem_fiber P _ x).mpr rfl, ?_⟩
  intro q hq
  exact ((mem_fiber P q x).mp hq).symm

/-- Every actual assignment occurs exactly once in the profile fibers. -/
theorem sum_card_fiber (P : Labeling V s a) :
    ∑ p : Profile I s a, (fiber P p).card = Fintype.card (∀ i, V i) := by
  simpa only [fiber, Finset.mem_univ, Finset.filter_true, Finset.card_univ] using
    Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (∀ i, V i)) Finset.univ (ofAssignment P)

theorem sum_cast_card_fiber (P : Labeling V s a) :
    ∑ p : Profile I s a, ((fiber P p).card : ℝ) =
      (Fintype.card (∀ i, V i) : ℝ) := by
  exact_mod_cast sum_card_fiber P

theorem inter_fiber_eq_filter (P : Labeling V s a)
    (A : Finset (∀ i, V i)) (p : Profile I s a) :
    A ∩ fiber P p = A.filter (fun x => ofAssignment P x = p) := by
  ext x
  simp only [Finset.mem_inter, mem_fiber, Finset.mem_filter]

/-- The same decomposition counts any prescribed actual assignment set. -/
theorem sum_card_inter_fiber (P : Labeling V s a) (A : Finset (∀ i, V i)) :
    ∑ p : Profile I s a, (A ∩ fiber P p).card = A.card := by
  simp_rw [inter_fiber_eq_filter]
  simpa only [Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter A Finset.univ (ofAssignment P)

theorem sum_cast_card_inter_fiber (P : Labeling V s a) (A : Finset (∀ i, V i)) :
    ∑ p : Profile I s a, ((A ∩ fiber P p).card : ℝ) = (A.card : ℝ) := by
  exact_mod_cast sum_card_inter_fiber P A

end SingletonTransfer.Regularity.ComplexPartition
