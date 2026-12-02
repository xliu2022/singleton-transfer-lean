module

public import SingletonTransfer.Weighted.InjectionAnchorEvents

/-! A single actual injection anchor has precisely the original product law. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.InjectionChannel

open WeightedKernel Reduced.Sampling

universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem anchorEvent_mass_one (hn : ∀ i, 1 ≤ Fintype.card (X i)) (C : Finset (∀ i, X i)) :
    mass (piWeight (fun i => uniformWeight (Fin 1 ↪ X i))) (anchorEvent (fun _ : Fin 1 => C)) =
      mass (piWeight (fun i => uniformWeight (X i))) C := by
  classical
  have h := jointMean_product_abs_le (ε := 0) le_rfl hn
    (fun j hj _ => by
      have hj0 : j = 0 := by omega
      subst j
      simp only [error,Fintype.card_fin,Nat.cast_zero,zero_div,le_refl])
    (fun _ : Fin 1 => indicator C)
    (fun _ x => by by_cases hx : x ∈ C <;> simp [indicator,hx])
    (fun _ x => by by_cases hx : x ∈ C <;> simp [indicator,hx])
  simp only [jointMean,jointValue_indicator_eq,mean_indicator,
    Fin.prod_univ_one,Nat.cast_one,mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end SingletonTransfer.InjectionChannel
