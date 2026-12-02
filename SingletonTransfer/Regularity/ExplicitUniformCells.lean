module

public import SingletonTransfer.Regularity.UnaryProfileMass

/-! Exact uniform-cell identities retaining the caller's equality instance. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

/-- Relative density is independent of the computational equality decision. -/
theorem relativeDensity_decidableEq_eq {X : Type u} (d₁ d₂ : DecidableEq X)
    (E B : Finset X) : @relativeDensity X d₁ E B = @relativeDensity X d₂ E B := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  cases h
  rfl

variable {X : Type u} [Fintype X] [DecidableEq X] {A : Type v}

/-- Actual uniform intersection mass is exactly mass times density. -/
theorem mass_inter_labelCell_eq (p : X → A) (E : Finset X) (a : A) :
    mass (uniformWeight X) (E ∩ labelCell p a) =
      cellMass (uniformWeight X) p a * relativeDensity E (labelCell p a) := by
  rw [mass_uniform, cellMass_uniform]
  calc
    _ = (relativeDensity E (labelCell p a) * ((labelCell p a).card : ℝ)) /
        Fintype.card X := by rw [relativeDensity_mul_card]
    _ = _ := by ring

variable [Fintype A] [DecidableEq A]

/-- The exact finite cell decomposition with the caller's intersection operation. -/
theorem sum_mass_inter_labelCell (p : X → A) (E : Finset X) :
    (∑ a, mass (uniformWeight X) (E ∩ labelCell p a)) = mass (uniformWeight X) E := by
  have heq a : E ∩ labelCell p a = E.filter fun x => p x = a := by
    ext x
    simp only [Finset.mem_inter, mem_labelCell, Finset.mem_filter]
  simp only [heq]
  exact sum_mass_fibers _ _ _

end SingletonTransfer.Regularity
