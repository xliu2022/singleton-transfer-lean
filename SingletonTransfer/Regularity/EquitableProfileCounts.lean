module

public import SingletonTransfer.Regularity.ComplexBoundaryCells
public import SingletonTransfer.Regularity.CompleteConditionalCounts

/-!
# Uniform volumes of actual complete profiles

Every label on a realized boundary has target relative density reciprocal
to the size of its alphabet. Complete-complex counting then gives the same
nominal volume to every full profile. Positivity proves that all independent
label choices are actually realized.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- The product of reciprocal cell densities is the reciprocal of the
exact number of complete profiles. -/
theorem density_product_eq_inv_card_profile
    (I : Type u) [Fintype I] (s : ℕ) (a : ℕ → ℕ) (ha : a 1 = 1) :
    (∏ j ∈ Finset.Icc 2 s, ((a j : ℝ)⁻¹) ^ (Fintype.card I).choose j) =
      (Fintype.card (Profile I s a) : ℝ)⁻¹ := by
  rw [card_profile_from_two I s a ha]
  simp only [Nat.cast_prod, Nat.cast_pow, inv_pow, Finset.prod_inv_distrib]

/-- Positive alphabets give a positive number of complete profiles,
including when there are no higher faces. -/
theorem card_profile_pos
    (I : Type u) [Fintype I] (s : ℕ) (a : ℕ → ℕ) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) :
    0 < Fintype.card (Profile I s a) := by
  rw [card_profile_from_two I s a ha1]
  exact Finset.prod_pos fun j hj => pow_pos (ha j hj) _

theorem reciprocal_mem_unit_interval {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]
  {s : ℕ} {a : ℕ → ℕ}

/-- Actual cell regularity is required only above a nonempty lower boundary.
The prescribed density is the reciprocal of that face's alphabet size. -/
def RegularCells (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ p : Profile I s a, ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s →
    (lowerDomain (relation P p) X).Nonempty →
    RegularOn (relation P p X) (lowerDomain (relation P p) X)
      (LocalVertices.IsCliqueUnion
        (fun Z : Face (X.card - 1) I => relation P p Z.val) X (q X))
      ((a X.card : ℝ)⁻¹) (δ X.card)

variable [∀ i, Nonempty (V i)]

/-- The count of each actual profile differs from the equal-volume
prediction by the stated sum of lower-layer errors. -/
theorem card_fiber_approx_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    (hgap : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) <
      (Fintype.card (Profile I s a) : ℝ)⁻¹)
    (p : Profile I s a) :
    |((fiber P p).card : ℝ) -
      (Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)| ≤
      (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) *
        (Fintype.card (∀ i, V i) : ℝ) := by
  have h := card_completeDomain_approx_product_of_conditional_clique_regularity
    (relation P p) (relation_coherent P p) s q (fun j => (a j : ℝ)⁻¹) δ
    (fun X hX => relation_singleton_eq_univ P p ha1 hX) hq
    (fun j hj => reciprocal_mem_unit_interval (ha j hj)) hδ (hreg p)
    (by rwa [density_product_eq_inv_card_profile I s a ha1])
  rw [density_product_eq_inv_card_profile I s a ha1] at h
  simpa only [← fiber_eq_globalDomain, div_eq_mul_inv, mul_comm] using h

/-- An error budget relative to the nominal profile density gives balanced
volumes for every profile. -/
theorem card_fiber_relative_bounds_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (p : Profile I s a) :
    (1 - σ) * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) ≤
        (fiber P p).card ∧
      ((fiber P p).card : ℝ) ≤
        (1 + σ) * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) := by
  have hL : (0 : ℝ) < Fintype.card (Profile I s a) :=
    Nat.cast_pos.mpr (card_profile_pos I s a ha1 ha)
  have hgap : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) <
      (Fintype.card (Profile I s a) : ℝ)⁻¹ := by
    apply hbudget.trans_lt
    simpa only [div_eq_mul_inv, one_mul] using
      mul_lt_mul_of_pos_right hσ (inv_pos.mpr hL)
  have hcount := card_fiber_approx_of_regularCells P q δ ha1 ha hq hδ hreg hgap p
  have hcount' :
      |((fiber P p).card : ℝ) - (Fintype.card (Profile I s a) : ℝ)⁻¹ *
          (Fintype.card (∀ i, V i) : ℝ)| ≤
        (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) *
          (Fintype.card (∀ i, V i) : ℝ) := by
    simpa only [div_eq_mul_inv, mul_comm] using hcount
  have h := relative_bounds_of_abs_budget (Nat.cast_nonneg _) hcount'
    (by simpa only [div_eq_mul_inv] using hbudget)
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-- Every independent profile is realized by actual vertices. -/
theorem fiber_nonempty_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a)) (p : Profile I s a) :
    (fiber P p).Nonempty := by
  have h := (card_fiber_relative_bounds_of_regularCells
    P q δ ha1 ha hq hδ hreg hσ hbudget p).1
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := Nat.cast_pos.mpr Fintype.card_pos
  have hL : (0 : ℝ) < Fintype.card (Profile I s a) :=
    Nat.cast_pos.mpr (card_profile_pos I s a ha1 ha)
  have hc : (0 : ℝ) < (fiber P p).card :=
    (mul_pos (sub_pos.mpr hσ) (div_pos hN hL)).trans_le h
  exact Finset.card_pos.mp (by exact_mod_cast hc)

/-- Realizability makes the actual assignment-to-profile map surjective. -/
theorem ofAssignment_surjective_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a)) :
    Function.Surjective (ofAssignment P) := by
  intro p
  obtain ⟨x, hx⟩ := fiber_nonempty_of_regularCells P q δ ha1 ha hq hδ hreg hσ hbudget p
  exact ⟨x, (mem_fiber P p x).mp hx⟩

/-- Every label is realized above each actual lower boundary. -/
theorem boundary_label_surjective_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (p : Profile I s a) (X : ↥(completeFaces (I := I) s)) :
    Function.Surjective
      (fun x : ↥(lowerDomain (relation P p) X.val) => P.label X x.val) :=
  label_surjective_on_lowerDomain P p X
    (fiber_nonempty_of_regularCells P q δ ha1 ha hq hδ hreg hσ hbudget)

/-- There are exactly the prescribed number of distinct actual cells
above every lower boundary, with nonemptiness supplied by counting. -/
theorem card_boundary_cells_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (p : Profile I s a) (X : ↥(completeFaces (I := I) s)) :
    (Finset.univ.image (fun c : Fin (a X.val.card) =>
      relation P (Function.update p X c) X.val)).card = a X.val.card :=
  card_image_relation_update_of_fibers_nonempty P p X
    (fiber_nonempty_of_regularCells P q δ ha1 ha hq hδ hreg hσ hbudget)

end SingletonTransfer.Regularity.ComplexPartition
