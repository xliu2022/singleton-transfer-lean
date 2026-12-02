module

public import SingletonTransfer.Palette.FixedLinkTemplate

/-!
# An original coordinate link avoiding a whole color set
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

omit [Fintype V] in
theorem cooccurs_insertNth_coordinate {P : Palette 3 V} {s : Fin 3} {x : V}
    {t : Fin 2 → V} (ht : Fin.insertNth s x t ∈ P.tuples) (j : Fin 2) :
    P.Cooccurs x (t j) := by
  exact ⟨_, ht, s, s.succAbove j, Ne.symm (s.succAbove_ne j),
    by simp only [Fin.insertNth_apply_same], by simp only [Fin.insertNth_apply_succAbove]⟩

theorem conditionalDegree_le_square_compl_mass (P : Palette 3 V)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (s : Fin 3) (x : V) (S : Finset V)
    (havoid : ∀ y ∈ S, ¬ P.Cooccurs x y) :
    conditionalDegree P μ s x ≤ (1 - mass μ S) ^ 2 := by
  classical
  have htotal : (∑ y : V, ∑ z : V,
      if y ∉ S ∧ z ∉ S then μ y * μ z else 0) = mass μ Sᶜ ^ 2 := by
    have he (y z : V) : (if y ∉ S ∧ z ∉ S then μ y * μ z else 0) =
        (if y ∉ S then μ y else 0) * (if z ∉ S then μ z else 0) := by
      by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;> simp [hy, hz]
    simp_rw [he]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
    have hsum : (∑ y : V, if y ∉ S then μ y else 0) = mass μ Sᶜ := by
      rw [mass, ← Finset.sum_filter]
      congr 1
      ext y
      simp
    rw [hsum]
  rw [conditionalDegree_three_eq, ← mass_compl_eq_one_sub hμ S, ← htotal]
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  by_cases ht : Fin.insertNth s x ![y, z] ∈ P.tuples
  · have hy : y ∉ S := fun hy => havoid y hy (cooccurs_insertNth_coordinate ht 0)
    have hz : z ∉ S := fun hz => havoid z hz (cooccurs_insertNth_coordinate ht 1)
    simp [ht, hy, hz]
  · simp only [ht, ite_false]
    split
    · exact mul_nonneg (hμ.1 y) (hμ.1 z)
    · exact le_rfl

end SingletonTransfer.Palette
