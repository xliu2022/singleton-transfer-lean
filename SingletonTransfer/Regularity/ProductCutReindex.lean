module

public import SingletonTransfer.Regularity.ProductCutFractional
public import SingletonTransfer.Weighted.IndependentMarginals

/-! Product-cut bounds are invariant under a bijection of coordinate positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel

universe u v w
attribute [local instance] Classical.propDecidable
variable {I : Type u} {J : Type v} {V : Type w}
  [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J]

theorem ProductCutBound.equiv_pullback (μ : I → V → ℝ)
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (e : J ≃ I)
    {f : (J → V) → ℝ} {ε : ℝ}
    (hf : ProductCutBound (fun j => μ (e j)) f ε) :
    ProductCutBound μ (fun x => f (x ∘ e)) ε := by
  intro Z
  have hbox (x : I → V) : indicator (Fintype.piFinset Z) x =
      indicator (Fintype.piFinset (fun j => Z (e j))) (x ∘ e) := by
    have he : x ∈ Fintype.piFinset Z ↔ x ∘ e ∈ Fintype.piFinset (fun j => Z (e j)) := by
      simp only [Fintype.mem_piFinset, Function.comp_apply]
      exact e.surjective.forall
    by_cases hx : x ∈ Fintype.piFinset Z
    · simp only [indicator, ite_eq_left hx, ite_eq_left (he.mp hx)]
    · simp only [indicator, ite_eq_right hx, ite_eq_right (fun ht => hx (he.mpr ht))]
  rw [inner_eq_mean_mul]
  have he : mean (piWeight μ) (fun x => f (x ∘ e) * indicator (Fintype.piFinset Z) x) =
      mean (piWeight (fun j => μ (e j)))
        (fun x => f x * indicator (Fintype.piFinset (fun j => Z (e j))) x) := by
    simp_rw [hbox]
    exact mean_restrict_injective μ hμ e e.injective
      (fun x => f x * indicator (Fintype.piFinset (fun j => Z (e j))) x)
  rw [he, ← inner_eq_mean_mul]
  exact hf (fun j => Z (e j))

end SingletonTransfer.Regularity
