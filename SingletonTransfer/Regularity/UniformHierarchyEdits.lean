module

public import SingletonTransfer.Regularity.ComplexEditRegularity

/-!
# A uniform tolerance for editing a regular hierarchy

The alphabets, counting margin, and old and new regularity errors determine
one positive edit tolerance before any vertex classes or actual labels are
chosen. Uniformly small actual face edits then preserve every regular cell
and a positive proportion of every complete profile fiber.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators symmDiff
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

private theorem exists_pos_le_finite (S : Finset ℕ) (f : ℕ → ℝ)
    {b : ℝ} (hb : 0 < b) (hf : ∀ j ∈ S, 0 < f j) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ b ∧ ∀ j ∈ S, θ ≤ f j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨b, hb, le_rfl, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨θ, hθ, hθb, hθf⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min θ (f j), lt_min hθ (hf j (Finset.mem_insert_self j S)),
      (min_le_left _ _).trans hθb, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hθf i hi)

/-- A finite strict regularity margin admits one positive edit budget,
including an empty rank interval and a complex with no selected faces. -/
theorem exists_positive_uniform_label_edit_budget (M s : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (δ ε : ℕ → ℝ)
    (hgap : ∀ j ∈ Finset.Icc 2 s, δ j < ρ * (ε j) ^ 2) :
    ∃ θ : ℝ, 0 < θ ∧ (M : ℝ) * θ ≤ ρ / 2 ∧
      ∀ j ∈ Finset.Icc 2 s,
        δ j + ((M : ℝ) + 1) * θ ≤ (ρ - (M : ℝ) * θ) * (ε j) ^ 2 := by
  let f : ℕ → ℝ := fun j =>
    (ρ * (ε j) ^ 2 - δ j) / (2 * ((M : ℝ) + 1) * (1 + (ε j) ^ 2))
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
  have hf : ∀ j ∈ Finset.Icc 2 s, 0 < f j := by
    intro j hj
    exact div_pos (sub_pos.mpr (hgap j hj)) (by positivity)
  obtain ⟨θ, hθ, hbase, hsteps⟩ := exists_pos_le_finite (Finset.Icc 2 s) f
    (div_pos hρ hden) hf
  refine ⟨θ, hθ, ?_, ?_⟩
  · have hb := (le_div_iff₀ hden).mp hbase
    nlinarith only [hb, hθ.le]
  · intro j hj
    have hdenj : 0 < 2 * ((M : ℝ) + 1) * (1 + (ε j) ^ 2) := by positivity
    have hb := (le_div_iff₀ hdenj).mp (hsteps j hj)
    have hn : 0 ≤ ((M : ℝ) + 1) * θ * (1 + (ε j) ^ 2) := by positivity
    have hsq : 0 ≤ θ * (ε j) ^ 2 := mul_nonneg hθ.le (sq_nonneg _)
    nlinarith only [hb, hn, hsq]

variable {I : Type u} [Fintype I]

/-- A constant face-edit budget loses at most one copy for each selected face. -/
theorem lowerLabelEditSum_const_le (s : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (X : Finset I) :
    lowerLabelEditSum (s := s) (fun _ => θ) X ≤
      ((completeFaces (I := I) s).card : ℝ) * θ := by
  unfold lowerLabelEditSum
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hθ
  have hcard :
      (Finset.univ.filter fun Y : ↥(completeFaces (I := I) s) =>
        Y.val ⊆ X ∧ Y.val.card < X.card).card ≤ (completeFaces (I := I) s).card := by
    simpa only [Fintype.card_coe] using (Finset.card_le_univ
      (Finset.univ.filter fun Y : ↥(completeFaces (I := I) s) =>
        Y.val ⊆ X ∧ Y.val.card < X.card))
  exact_mod_cast hcard

variable [LinearOrder I]

/-- One tolerance, fixed before the vertex classes and both actual hierarchies,
preserves all regular cells and half the guaranteed profile volume. -/
theorem exists_uniform_hierarchy_edit_tolerance (s : ℕ) (a : ℕ → ℕ)
    (q : Finset I → ℕ) (δ ε : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hε : ∀ j ∈ Finset.Icc 2 s, 0 < ε j)
    {σ : ℝ} (hσ : σ < 1)
    (hcount : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (hgap : ∀ j ∈ Finset.Icc 2 s,
      δ j < ((1 - σ) / Fintype.card (Profile I s a)) * (ε j) ^ 2) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P Q : Labeling V s a),
        RegularCells P q δ →
        (∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
          θ * Fintype.card (LocalVertices V Y.val)) →
        RegularCells Q q ε ∧
        ∀ p : Profile I s a,
          ((1 - σ) / Fintype.card (Profile I s a) / 2) *
              (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber Q p).card ∧
          (fiber Q p).Nonempty := by
  let ρ : ℝ := (1 - σ) / Fintype.card (Profile I s a)
  let M : ℕ := (completeFaces (I := I) s).card
  have hρ : 0 < ρ :=
    div_pos (sub_pos.mpr hσ) (Nat.cast_pos.mpr (card_profile_pos I s a ha1 ha))
  obtain ⟨θ, hθ, htotal, hsteps⟩ :=
    exists_positive_uniform_label_edit_budget M s hρ δ ε hgap
  refine ⟨θ, hθ, ?_⟩
  intro V _ _ P Q hreg hedit
  have hlocal (X : Finset I) :
      lowerLabelEditSum (s := s) (fun _ => θ) X ≤ (M : ℝ) * θ :=
    lowerLabelEditSum_const_le s hθ.le X
  have hsmall (X : ↥(completeFaces (I := I) s)) (_hX : 2 ≤ X.val.card) :
      lowerLabelEditSum (s := s) (fun _ => θ) X.val < ρ :=
    (hlocal X.val).trans_lt (htotal.trans_lt (by linarith))
  have hbudget (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card) :
      δ X.val.card + lowerLabelEditSum (s := s) (fun _ => θ) X.val + θ ≤
        (ρ - lowerLabelEditSum (s := s) (fun _ => θ) X.val) * (ε X.val.card) ^ 2 := by
    have hj : X.val.card ∈ Finset.Icc 2 s :=
      Finset.mem_Icc.mpr ⟨hX, ((mem_completeFaces s X.val).mp X.property).2⟩
    calc
      _ ≤ δ X.val.card + ((M : ℝ) + 1) * θ := by linarith [hlocal X.val]
      _ ≤ (ρ - (M : ℝ) * θ) * (ε X.val.card) ^ 2 := hsteps X.val.card hj
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hlocal X.val]) (sq_nonneg _)
  refine ⟨regularCells_of_small_label_edits P Q q δ ε ha1 ha hq hδ hε hreg
    hσ hcount (fun _ => θ) hedit hsmall hbudget, ?_⟩
  intro p
  have hold : ρ * (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber P p).card := by
    have h := (card_fiber_relative_bounds_of_regularCells P q δ ha1 ha hq hδ
      hreg hσ hcount p).1
    convert h using 1
    dsimp [ρ]
    ring
  have hchange := (abs_card_sub_card_le_symmDiff (fiber P p) (fiber Q p)).trans
    (fiber_edit_bound P Q p (fun _ => θ) hedit)
  have hsum : (∑ _Y : ↥(completeFaces (I := I) s), θ) = (M : ℝ) * θ := by
    simp [M]
  rw [hsum] at hchange
  have hloss := mul_le_mul_of_nonneg_right htotal
    (Nat.cast_nonneg (Fintype.card (∀ i, V i)) :
      (0 : ℝ) ≤ Fintype.card (∀ i, V i))
  have hvol : (ρ / 2) * (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber Q p).card := by
    have h := (abs_le.mp hchange).2
    nlinarith only [hold, h, hloss]
  refine ⟨hvol, ?_⟩
  have hpos : (0 : ℝ) < (fiber Q p).card :=
    (mul_pos (div_pos hρ (by norm_num)) (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hvol
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

end SingletonTransfer.Regularity.ComplexPartition
