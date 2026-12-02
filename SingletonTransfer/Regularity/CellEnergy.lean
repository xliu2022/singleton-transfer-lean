module

public import SingletonTransfer.Regularity.RefinementEnergy

/-!
# Energy increments from cellwise witnesses

Witness sets belonging to distinct old cells are disjoint. Their signed
indicators can therefore be combined without cancellations and with exact
square norm equal to their total mass. This gives an energy increment
proportional to the mass of irregular cells once all witnesses are measurable
in the refined partition.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w}
  [Fintype X] [Fintype A] [Fintype B]

omit [Fintype X] [Fintype A] [Fintype B] in
/-- At a point, at most the witness in that point's own cell contributes. -/
theorem cell_test_sum_eq (p : X → A) (S : A → Finset X)
    (hS : ∀ a, ∀ x ∈ S a, p x = a) (J : Finset A) (c : A → ℝ) (x : X) :
    (∑ a ∈ J, c a * indicator (S a) x) =
      if p x ∈ J then c (p x) * indicator (S (p x)) x else 0 := by
  classical
  have hz (a : A) (hne : a ≠ p x) : indicator (S a) x = 0 := by
    have hx : x ∉ S a := fun hx => hne (hS a x hx).symm
    simp [indicator, hx]
  by_cases hx : p x ∈ J
  · rw [ite_eq_left hx]
    apply Finset.sum_eq_single_of_mem (p x) hx
    intro a _ hne
    rw [hz a hne, mul_zero]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ p x := fun h => hx (h ▸ ha)
    rw [hz a hne, mul_zero]

omit [Fintype A] [Fintype B] in
/-- Exact norm of a linear combination of witnesses in different cells. -/
theorem normSq_cell_test_sum (μ : X → ℝ) (p : X → A) (S : A → Finset X)
    (hS : ∀ a, ∀ x ∈ S a, p x = a) (J : Finset A) (c : A → ℝ) :
    normSq μ (fun x => ∑ a ∈ J, c a * indicator (S a) x) =
      ∑ a ∈ J, c a ^ 2 * mass μ (S a) := by
  have hpoint (x : X) : (∑ a ∈ J, c a * indicator (S a) x) ^ 2 =
      ∑ a ∈ J, c a ^ 2 * indicator (S a) x := by
    rw [cell_test_sum_eq p S hS J c x,
      cell_test_sum_eq p S hS J (fun a => c a ^ 2) x]
    by_cases hx : p x ∈ J <;> simp [hx, mul_pow, indicator_sq]
  simp only [normSq, hpoint, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ x, μ x * (c a ^ 2 * indicator (S a) x)) =
        c a ^ 2 * mean μ (indicator (S a)) := by
      rw [mean, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [mean_indicator]

omit [Fintype A] [Fintype B] in
theorem inner_cell_test_sum (μ f : X → ℝ) (S : A → Finset X)
    (J : Finset A) (c : A → ℝ) :
    inner μ f (fun x => ∑ a ∈ J, c a * indicator (S a) x) =
      ∑ a ∈ J, c a * inner μ f (indicator (S a)) := by
  simp only [inner, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype X] [Fintype A] [Fintype B] in
theorem cell_test_sum_factors (q : X → B) (S : A → Finset X)
    (J : Finset A) (c : A → ℝ)
    (hS : ∀ a ∈ J, (indicator (S a)).FactorsThrough q) :
    (fun x => ∑ a ∈ J, c a * indicator (S a) x).FactorsThrough q := by
  intro x y hxy
  apply Finset.sum_congr rfl
  intro a ha
  rw [hS a ha hxy]

/-- Signing the disjoint cell witnesses gives the sum of their absolute
discrepancies, with no loss from cancellation between cells. -/
theorem sum_abs_cell_discrepancy_sq_le_increment {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f : X → ℝ)
    (hpq : p.FactorsThrough q) (S : A → Finset X)
    (hS : ∀ a, ∀ x ∈ S a, p x = a) (J : Finset A)
    (hmeas : ∀ a ∈ J, (indicator (S a)).FactorsThrough q) :
    (∑ a ∈ J, |inner μ (fun x => f x - conditionalAverage μ p f x)
      (indicator (S a))|) ^ 2 ≤
      (partitionEnergy μ q f - partitionEnergy μ p f) *
        (∑ a ∈ J, mass μ (S a)) := by
  let D (a : A) := inner μ (fun x => f x - conditionalAverage μ p f x)
    (indicator (S a))
  let c (a : A) : ℝ := if 0 ≤ D a then 1 else -1
  let g (x : X) := ∑ a ∈ J, c a * indicator (S a) x
  have hc (a : A) : c a ^ 2 = 1 := by
    dsimp [c]
    split_ifs <;> norm_num
  have hsign (a : A) : c a * D a = |D a| := by
    by_cases ha : 0 ≤ D a
    · simp [c, ha, abs_of_nonneg ha]
    · simp [c, ha, abs_of_neg (lt_of_not_ge ha)]
  have hn : normSq μ g = ∑ a ∈ J, mass μ (S a) := by
    change normSq μ (fun x => ∑ a ∈ J, c a * indicator (S a) x) = _
    rw [normSq_cell_test_sum μ p S hS J c]
    simp only [hc, one_mul]
  have hi : inner μ (fun x => f x - conditionalAverage μ p f x) g =
      ∑ a ∈ J, |D a| := by
    rw [show g = (fun x => ∑ a ∈ J, c a * indicator (S a) x) from rfl,
      inner_cell_test_sum]
    exact Finset.sum_congr rfl fun a _ => hsign a
  have h := test_discrepancy_sq_le_increment hμ p q f g hpq
    (cell_test_sum_factors q S J c hmeas)
  rw [hn, hi] at h
  exact h

/-- Relative witnesses of size at least `δ` of their old cells force an
energy increment at least `δ³` times the total mass of these cells. -/
theorem cell_witness_energy_increment {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f : X → ℝ)
    (hpq : p.FactorsThrough q) (S : A → Finset X)
    (hS : ∀ a, ∀ x ∈ S a, p x = a) (J : Finset A)
    (hmeas : ∀ a ∈ J, (indicator (S a)).FactorsThrough q)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ a ∈ J, δ * cellMass μ p a ≤ mass μ (S a))
    (hdisc : ∀ a ∈ J, δ * mass μ (S a) ≤
      |inner μ (fun x => f x - conditionalAverage μ p f x) (indicator (S a))|) :
    partitionEnergy μ p f + δ ^ 3 * (∑ a ∈ J, cellMass μ p a) ≤
      partitionEnergy μ q f := by
  let M := ∑ a ∈ J, mass μ (S a)
  let D := ∑ a ∈ J, |inner μ (fun x => f x - conditionalAverage μ p f x)
    (indicator (S a))|
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ => mass_nonneg hμ (S a)
  have hD : 0 ≤ D := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hmass : δ * (∑ a ∈ J, cellMass μ p a) ≤ M := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hsize
  have hdev : δ * M ≤ D := by
    dsimp [M, D]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hdisc
  have hcs : D ^ 2 ≤ (partitionEnergy μ q f - partitionEnergy μ p f) * M :=
    sum_abs_cell_discrepancy_sq_le_increment hμ p q f hpq S hS J hmeas
  have hinc : 0 ≤ partitionEnergy μ q f - partitionEnergy μ p f :=
    sub_nonneg.mpr (partitionEnergy_mono hμ p q f hpq)
  have hstep : δ ^ 3 * (∑ a ∈ J, cellMass μ p a) ≤
      partitionEnergy μ q f - partitionEnergy μ p f := by
    by_cases hz : M = 0
    · have hm := mul_le_mul_of_nonneg_left hmass (sq_nonneg δ)
      rw [hz] at hm
      nlinarith [hm]
    · have hpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
      have hs : (δ * M) ^ 2 ≤ D ^ 2 :=
        (sq_le_sq₀ (mul_nonneg hδ hM) hD).mpr hdev
      have he : δ ^ 2 * M ≤ partitionEnergy μ q f - partitionEnergy μ p f := by
        apply (mul_le_mul_iff_left₀ hpos).mp
        nlinarith only [hs, hcs]
      calc
        _ = δ ^ 2 * (δ * (∑ a ∈ J, cellMass μ p a)) := by ring
        _ ≤ δ ^ 2 * M := mul_le_mul_of_nonneg_left hmass (sq_nonneg δ)
        _ ≤ _ := he
  linarith

/-- In particular, irregular-cell mass at least `δ` gives a `δ⁴` increment. -/
theorem cell_witness_energy_increment_of_mass {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f : X → ℝ)
    (hpq : p.FactorsThrough q) (S : A → Finset X)
    (hS : ∀ a, ∀ x ∈ S a, p x = a) (J : Finset A)
    (hmeas : ∀ a ∈ J, (indicator (S a)).FactorsThrough q)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ a ∈ J, δ * cellMass μ p a ≤ mass μ (S a))
    (hdisc : ∀ a ∈ J, δ * mass μ (S a) ≤
      |inner μ (fun x => f x - conditionalAverage μ p f x) (indicator (S a))|)
    (hmass : δ ≤ ∑ a ∈ J, cellMass μ p a) :
    partitionEnergy μ p f + δ ^ 4 ≤ partitionEnergy μ q f := by
  have h := cell_witness_energy_increment hμ p q f hpq S hS J hmeas hδ hsize hdisc
  have hm := mul_le_mul_of_nonneg_left hmass (pow_nonneg hδ 3)
  nlinarith only [h, hm]

end SingletonTransfer.Regularity
