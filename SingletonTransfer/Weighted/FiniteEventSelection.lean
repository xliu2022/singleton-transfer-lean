module

public import SingletonTransfer.Weighted.SetSections

/-! # Selecting actual points after excluding two controlled bad events -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

universe u

theorem exists_mem_outside_two_of_mass {X : Type u} [DecidableEq X]
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E B C : Finset X)
    (h : mass μ B + mass μ C < mass μ E) :
    ∃ x ∈ E, x ∉ B ∧ x ∉ C := by
  classical
  by_contra hn
  have hsub : E ⊆ B ∪ C := by
    intro x hx
    by_cases hB : x ∈ B
    · exact Finset.mem_union.mpr (Or.inl hB)
    · by_cases hC : x ∈ C
      · exact Finset.mem_union.mpr (Or.inr hC)
      · exact False.elim (hn ⟨x, hx, hB, hC⟩)
  exact (not_le_of_gt h) ((mass_mono hμ hsub).trans (mass_union_le hμ B C))

end SingletonTransfer.WeightedKernel
