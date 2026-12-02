module

public import SingletonTransfer.Regularity.Relative

/-!
# Discrepancy on finite unions of an intersection-closed test family

The discrepancy of two finite sets satisfies the exact inclusion-exclusion
identity. Induction on an actual finite union therefore gives the factor
`2^q - 1` from single-test estimates. The regularity conversion pays the
square of the requested final error, including for small single tests.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

variable {X : Type u} [DecidableEq X]

/-- The actual edge-count discrepancy satisfies inclusion-exclusion. -/
theorem discrepancy_union (E A B : Finset X) (d : ℝ) :
    discrepancy E (A ∪ B) d =
      discrepancy E A d + discrepancy E B d - discrepancy E (A ∩ B) d := by
  have hAB : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have hE : (((E ∩ A) ∪ (E ∩ B)).card : ℝ) + ((E ∩ A) ∩ (E ∩ B)).card =
      (E ∩ A).card + (E ∩ B).card := by
    exact_mod_cast Finset.card_union_add_card_inter (E ∩ A) (E ∩ B)
  have hi : (E ∩ A) ∩ (E ∩ B) = E ∩ (A ∩ B) := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [← Finset.inter_union_distrib_left, hi] at hE
  have hABd := congrArg (fun x : ℝ => d * x) hAB
  dsimp only [discrepancy]
  nlinarith only [hABd, hE]

/-- A finite union of genuine single tests has at most `2^card(s)-1`
times the single-test discrepancy budget. -/
theorem DiscrepancyOn.biUnion_bound
    {E Ω : Finset X} {test : Finset X → Prop} {d ε : ℝ}
    (h : DiscrepancyOn E Ω test d ε)
    (hinter : ∀ A B, test A → test B → test (A ∩ B))
    {J : Type v} [DecidableEq J] (s : Finset J) (A : J → Finset X)
    (hA : ∀ j ∈ s, test (A j)) (hAΩ : ∀ j ∈ s, A j ⊆ Ω) :
    |discrepancy E (s.biUnion A) d| ≤
      ((2 : ℝ) ^ s.card - 1) * ε * (Ω.card : ℝ) := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [discrepancy]
  | @insert j s hj ih =>
    have hAj := hA j (Finset.mem_insert_self j s)
    have hAjΩ := hAΩ j (Finset.mem_insert_self j s)
    have hrest := ih A (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (fun i hi => hAΩ i (Finset.mem_insert_of_mem hi))
    have hcap := ih (fun i => A j ∩ A i)
      (fun i hi => hinter _ _ hAj (hA i (Finset.mem_insert_of_mem hi)))
      (fun _ _ => Finset.inter_subset_left.trans hAjΩ)
    rw [Finset.biUnion_insert, discrepancy_union]
    calc
      _ ≤ |discrepancy E (A j) d + discrepancy E (s.biUnion A) d| +
          |discrepancy E (A j ∩ s.biUnion A) d| := abs_sub _ _
      _ ≤ |discrepancy E (A j) d| + |discrepancy E (s.biUnion A) d| +
          |discrepancy E (A j ∩ s.biUnion A) d| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ε * (Ω.card : ℝ) +
          ((2 : ℝ) ^ s.card - 1) * ε * (Ω.card : ℝ) +
          ((2 : ℝ) ^ s.card - 1) * ε * (Ω.card : ℝ) := by
        rw [Finset.inter_biUnion]
        exact add_le_add (add_le_add (h _ hAj hAjΩ) hrest) hcap
      _ = _ := by
        rw [Finset.card_insert_of_notMem hj, pow_succ]
        ring

/-- An actual union of `q` members of a specified single-test family. -/
def IsTestUnion (test : Finset X → Prop) (q : ℕ) (B : Finset X) : Prop :=
  ∃ A : Fin q → Finset X, (∀ j, test (A j)) ∧ Finset.univ.biUnion A = B

/-- Single-test discrepancies control actual unions with the exact
inclusion-exclusion factor. -/
theorem DiscrepancyOn.testUnion
    {E Ω : Finset X} {test : Finset X → Prop} {d ε : ℝ}
    (h : DiscrepancyOn E Ω test d ε)
    (hinter : ∀ A B, test A → test B → test (A ∩ B)) (q : ℕ) :
    DiscrepancyOn E Ω (IsTestUnion test q) d (((2 : ℝ) ^ q - 1) * ε) := by
  rintro B ⟨A, hA, rfl⟩ hBΩ
  have hAΩ : ∀ j ∈ (Finset.univ : Finset (Fin q)), A j ⊆ Ω := by
    intro j _ x hx
    exact hBΩ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
  simpa only [Finset.card_univ, Fintype.card_fin] using
    h.biUnion_bound hinter Finset.univ A (fun j _ => hA j) hAΩ

/-- The convenient `2^q` version of the exact finite-union bound. -/
theorem DiscrepancyOn.testUnion_pow
    {E Ω : Finset X} {test : Finset X → Prop} {d ε : ℝ}
    (h : DiscrepancyOn E Ω test d ε)
    (hinter : ∀ A B, test A → test B → test (A ∩ B)) (q : ℕ) (hε : 0 ≤ ε) :
    DiscrepancyOn E Ω (IsTestUnion test q) d ((2 : ℝ) ^ q * ε) := by
  intro B hB hBΩ
  refine (h.testUnion hinter q B hB hBΩ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hε) (Nat.cast_nonneg _)

/-- A square error budget converts single-test discrepancy into
regularity for all unions of the requested number of tests. -/
theorem DiscrepancyOn.regularOn_testUnion
    {E Ω : Finset X} {test : Finset X → Prop} {d ε δ : ℝ}
    (h : DiscrepancyOn E Ω test d ε)
    (hinter : ∀ A B, test A → test B → test (A ∩ B)) (q : ℕ)
    (hε : 0 ≤ ε) (hΩ : Ω.Nonempty) (hδ : 0 < δ)
    (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) :
    RegularOn E Ω (IsTestUnion test q) d δ := by
  have hsquare : DiscrepancyOn E Ω (IsTestUnion test q) d (δ ^ 2) := by
    intro B hB hBΩ
    exact (h.testUnion_pow hinter q hε B hB hBΩ).trans
      (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _))
  exact hsquare.regularOn hΩ hδ

/-- One-test regularity also controls small tests before the union
conversion, provided the prescribed density lies in `[0,1]`. -/
theorem RegularOn.testUnion
    {E Ω : Finset X} {test : Finset X → Prop} {d ε δ : ℝ}
    (h : RegularOn E Ω test d ε)
    (hinter : ∀ A B, test A → test B → test (A ∩ B)) (q : ℕ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hΩ : Ω.Nonempty) (hδ : 0 < δ) (hbudget : (2 : ℝ) ^ q * ε ≤ δ ^ 2) :
    RegularOn E Ω (IsTestUnion test q) d δ :=
  (h.discrepancyOn hd hε).regularOn_testUnion hinter q hε hΩ hδ hbudget

end SingletonTransfer.Regularity
