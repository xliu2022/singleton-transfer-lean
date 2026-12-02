module

public import SingletonTransfer.Regularity.RefinementEnergy

/-!
# Bounded finite approximation by witness refinements

Repeatedly splitting by a failing test gives a genuine finite partition.
Each split increases energy by at least `ε²`; energy is at most one. The
number of labels is bounded independently of the size of the probability
space and of the number of tests. This is a finite test-approximation lemma,
not the multilevel hypergraph regularity and embedding theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w} [Fintype X]

/-- Injectively relabelling cells leaves their conditional averages unchanged. -/
theorem conditionalAverage_comp_injective (μ : X → ℝ) (p : X → A) (f : X → ℝ)
    (a : A → B) (ha : Function.Injective a) :
    conditionalAverage μ (a ∘ p) f = conditionalAverage μ p f := by
  funext x
  simp only [conditionalAverage, cellAverage, cellMass, cellTotal,
    Palette.pushWeight, Function.comp_apply, ha.eq_iff]

theorem partitionEnergy_comp_injective (μ : X → ℝ) (p : X → A) (f : X → ℝ)
    (a : A → B) (ha : Function.Injective a) :
    partitionEnergy μ (a ∘ p) f = partitionEnergy μ p f := by
  simp only [partitionEnergy, conditionalAverage_comp_injective μ p f a ha]

/-- Every specified test has small weighted discrepancy from the conditional average. -/
def ApproximatesTests (μ : X → ℝ) (p : X → A) (f : X → ℝ)
    (T : Set (Finset X)) (ε : ℝ) : Prop :=
  ∀ S ∈ T, |inner μ (fun x => f x - conditionalAverage μ p f x) (indicator S)| ≤ ε

variable [Fintype A]

/-- After at most `n` witness splits, either all tests are approximated or
the energy has reached at least `n*ε²`. -/
theorem exists_refinement_or_energy {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (p : X → A) (f : X → ℝ)
    (T : Set (Finset X)) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    ∃ N : ℕ, ∃ q : X → Fin N,
      N ≤ Fintype.card A * 2 ^ n ∧ p.FactorsThrough q ∧
        (ApproximatesTests μ q f T ε ∨ ε ^ 2 * (n : ℝ) ≤ partitionEnergy μ q f) := by
  classical
  induction n with
  | zero =>
    let e := Fintype.equivFin A
    refine ⟨Fintype.card A, e ∘ p, by simp, ?_, Or.inr ?_⟩
    · intro x y h
      exact e.injective h
    · simpa only [Nat.cast_zero, mul_zero] using partitionEnergy_nonneg hμ.1 (e ∘ p) f
  | succ n ih =>
    obtain ⟨N, q, hN, hpq, hout⟩ := ih
    by_cases hgood : ApproximatesTests μ q f T ε
    · refine ⟨N, q, ?_, hpq, Or.inl hgood⟩
      exact hN.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ n)))
    · have henergy := hout.resolve_left hgood
      unfold ApproximatesTests at hgood
      push Not at hgood
      obtain ⟨S, hST, hS⟩ := hgood
      let e := Fintype.equivFin (Fin N × Bool)
      let q' : X → Fin (Fintype.card (Fin N × Bool)) := e ∘ splitBySet q S
      have hq' : partitionEnergy μ q' f = partitionEnergy μ (splitBySet q S) f :=
        partitionEnergy_comp_injective μ (splitBySet q S) f e e.injective
      refine ⟨Fintype.card (Fin N × Bool), q', ?_, ?_, Or.inr ?_⟩
      · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ]
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right 2 hN
      · intro x y h
        apply hpq
        exact congrArg Prod.fst (e.injective h)
      · rw [hq', Nat.cast_add, Nat.cast_one]
        have hstep := splitBySet_energy_increment hμ q f S hε hS.le
        nlinarith

/-- Any iteration bound with `L*ε²>1` forces an approximating finite
refinement, with at most `card A * 2^L` labels. -/
theorem exists_bounded_test_approximation {μ f : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (p : X → A) (T : Set (Finset X)) {ε : ℝ} (hε : 0 ≤ ε)
    (L : ℕ) (hL : 1 < ε ^ 2 * (L : ℝ)) :
    ∃ N : ℕ, ∃ q : X → Fin N,
      N ≤ Fintype.card A * 2 ^ L ∧ p.FactorsThrough q ∧ ApproximatesTests μ q f T ε := by
  obtain ⟨N, q, hN, hpq, hgood | henergy⟩ := exists_refinement_or_energy hμ p f T hε L
  · exact ⟨N, q, hN, hpq, hgood⟩
  · exact (not_lt_of_ge (henergy.trans (partitionEnergy_le_one hμ hf q)) hL).elim

omit [Fintype X] [Fintype A] in
/-- The number of refinement steps is chosen before the finite probability
space, initial partition, function and test family. -/
theorem exists_uniform_test_approximation_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ (X : Type u) [Fintype X] (A : Type v) [Fintype A]
      (μ f : X → ℝ), Palette.IsProbabilityWeight μ →
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (p : X → A) (T : Set (Finset X)),
        ∃ N : ℕ, ∃ q : X → Fin N,
          N ≤ Fintype.card A * 2 ^ L ∧ p.FactorsThrough q ∧
            ApproximatesTests μ q f T ε := by
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε ^ 2)
  have hL' : 1 < ε ^ 2 * (L : ℝ) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h := (div_lt_iff₀ hε2).mp hL
    simpa only [mul_comm] using h
  refine ⟨L, ?_⟩
  intro X _ A _ μ f hμ hf p T
  exact exists_bounded_test_approximation hμ hf p T hε.le L hL'

end SingletonTransfer.Regularity
