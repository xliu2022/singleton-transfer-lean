module

public import SingletonTransfer.Palette.RootCollisionMass
public import SingletonTransfer.Palette.RootForcing

/-!
# Mass budgets for unions of independent color sets

A finite priority choice partitions the actual union into root-label
classes contained in the given independent sets. The exact collision
bound and finite Cauchy--Schwarz control its total mass by both the number
of sets and the square root of that number.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {n : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

def independentCoverLabels (S : Fin n → Finset V) (x : V) : Option (Fin n) :=
  if h : ∃ i, x ∈ S i then some h.choose else none

omit [Fintype V] in
theorem independentCoverLabels_eq_none (S : Fin n → Finset V) (x : V) :
    independentCoverLabels S x = none ↔ ¬ ∃ i, x ∈ S i := by
  by_cases h : ∃ i, x ∈ S i <;> simp only [independentCoverLabels, h, dite_true, dite_false,
    Option.some_ne_none, not_true_eq_false, not_false_eq_true]

omit [Fintype V] in
theorem mem_of_independentCoverLabels_eq_some (S : Fin n → Finset V) {x : V} {i : Fin n}
    (h : independentCoverLabels S x = some i) : x ∈ S i := by
  by_cases hx : ∃ j, x ∈ S j
  · rw [independentCoverLabels, dite_eq_left hx] at h
    exact Option.some.inj h ▸ hx.choose_spec
  · rw [independentCoverLabels, dite_eq_right hx] at h
    cases h

omit [Fintype V] in
theorem noRepeated_independentCoverLabels (P : Palette 3 V) (S : Fin n → Finset V)
    (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, ¬ P.Cooccurs x y) :
    NoRepeatedRootLabels P (independentCoverLabels S) := by
  intro t ht j l i hj hl
  by_contra hne
  exact hS i (t j) (mem_of_independentCoverLabels_eq_some S hj)
    (t l) (mem_of_independentCoverLabels_eq_some S hl) ⟨t, ht, j, l, hne, rfl, rfl⟩

theorem rootBlockMass_independentCoverLabels_le (S : Fin n → Finset V)
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (i : Fin n) :
    rootBlockMass μ (independentCoverLabels S) i ≤ mass μ (S i) := by
  apply mass_mono hμ
  intro x hx
  exact mem_of_independentCoverLabels_eq_some S ((mem_rootBlockColors _ _ _).mp hx)

theorem sum_rootBlockMass_independentCoverLabels (S : Fin n → Finset V)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    (∑ i, rootBlockMass μ (independentCoverLabels S) i) = mass μ (Finset.univ.biUnion S) := by
  have he : rootDataColors (independentCoverLabels S) = (Finset.univ.biUnion S)ᶜ := by
    ext x
    simp only [mem_rootDataColors, independentCoverLabels_eq_none, Finset.mem_compl,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
  have h := rootDataMass_add_rootBlockMass hμ (independentCoverLabels S)
  rw [he, mass_compl_eq_one_sub hμ] at h
  linarith only [h]

/-- This two-part budget is uniform in the ambient alphabet and permits
empty sets and an empty family of sets. -/
theorem independent_cover_mass_bounds (P : Palette 3 V) (S : Fin n → Finset V)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, ¬ P.Cooccurs x y)
    {b d t : ℝ} (hsmall : ∀ i, mass μ (S i) ≤ b)
    (hd : d < P.weightedValue μ) (hcoef : 0 < 3 - 2 * b)
    (hbudget : 1 - d ≤ (3 - 2 * b) * t) :
    mass μ (Finset.univ.biUnion S) ≤ (n : ℝ) * b ∧
      mass μ (Finset.univ.biUnion S) ^ 2 ≤ (n : ℝ) * t := by
  let ρ := independentCoverLabels S
  let v := rootBlockMass μ ρ
  have hv (i : Fin n) : v i ≤ b := (rootBlockMass_independentCoverLabels_le S hμ.1 i).trans (hsmall i)
  have hsum := sum_rootBlockMass_independentCoverLabels S hμ
  change (∑ i, v i) = mass μ (Finset.univ.biUnion S) at hsum
  have hcube : (∑ i, v i ^ 3) ≤ b * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (hv i) (sq_nonneg (v i))
    nlinarith only [h]
  have hvalue := (noRepeated_independentCoverLabels P S hS).weightedValue_le_cubic ρ hμ
  change P.weightedValue μ ≤ 1 - 3 * (∑ i, v i ^ 2) + 2 * (∑ i, v i ^ 3) at hvalue
  have hsquare : (∑ i, v i ^ 2) ≤ t := by
    apply (mul_le_mul_iff_of_pos_left hcoef).mp
    nlinarith only [hvalue, hcube, hd, hbudget]
  rw [← hsum]
  constructor
  · calc
      _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => hv i
      _ = _ := by simp
  · have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) v
    have hc' : (∑ i, v i) ^ 2 ≤ (n : ℝ) * ∑ i, v i ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] using hc
    exact hc'.trans (mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg n))

end SingletonTransfer.Palette
