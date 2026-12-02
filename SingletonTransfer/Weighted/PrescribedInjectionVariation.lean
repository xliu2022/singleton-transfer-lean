module

public import SingletonTransfer.Weighted.PrescribedInjectionMarginals
public import SingletonTransfer.Weighted.InjectionChannelDomination

/-! Exact unused-value laws and their uniform perturbation bounds. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {P : Type u} {X : Type v} [Fintype X] [DecidableEq X]
  {S : Finset P} (a : S ↪ X)

theorem freeVal_pushWeight_eq_row (hSX : S.card < Fintype.card X) :
    Palette.pushWeight (Subtype.val : FreeVal a → X) (uniformWeight (FreeVal a)) =
      fun x => uniformWeight X x * InjectionChannel.kernel a x := by
  funext x
  let f : X → ℝ := fun y => if y = x then 1 else 0
  have hm : Fintype.card S < Fintype.card X := by simpa only [Fintype.card_coe] using hSX
  have ht : mean (Palette.pushWeight (Subtype.val : FreeVal a → X)
      (uniformWeight (FreeVal a))) f =
      WeightedChannel.apply (uniformWeight X) InjectionChannel.kernel f a :=
    (mean_pushWeight _ _ f).trans
      ((mean_freeVal_eq_outsideMean a hSX f).trans (InjectionChannel.apply_eq_outsideMean hm f a).symm)
  simpa [mean,WeightedChannel.apply,f] using ht

theorem freeVal_pushWeight_le_two (hSX : S.card < Fintype.card X)
    (hlarge : 2*S.card ≤ Fintype.card X) (x : X) :
    Palette.pushWeight (Subtype.val : FreeVal a → X) (uniformWeight (FreeVal a)) x ≤
      2*uniformWeight X x := by
  rw [freeVal_pushWeight_eq_row a hSX]
  have hm : Fintype.card S < Fintype.card X := by simpa only [Fintype.card_coe] using hSX
  have hl : 2*Fintype.card S ≤ Fintype.card X := by simpa only [Fintype.card_coe] using hlarge
  have h := mul_le_mul_of_nonneg_left (InjectionChannel.kernel_le_two hm hl a x)
    (show 0 ≤ uniformWeight X x by unfold uniformWeight; positivity)
  simpa only [mul_comm] using h

theorem mean_freeVal_sub_uniform_abs_le (hSX : S.card < Fintype.card X)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |mean (uniformWeight (FreeVal a)) (fun x => f x.val) - mean (uniformWeight X) f| ≤
      (S.card : ℝ)/Fintype.card X := by
  have hm : Fintype.card S < Fintype.card X := by simpa only [Fintype.card_coe] using hSX
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Nat.zero_lt_of_lt hSX
  let : Nonempty (FreeVal a) := Fintype.card_pos_iff.mp (by rw [card_freeVal]; omega)
  let R := mean (uniformWeight (FreeVal a)) (fun x => f x.val)
  let B := ∑ p : S, f (a p)
  have hR0 : 0 ≤ R := by
    unfold R mean
    exact Finset.sum_nonneg fun x _ => mul_nonneg (isProbabilityWeight_uniformWeight.1 x) (hf0 x.val)
  have hR1 : R ≤ 1 := by
    have h := mean_mono (isProbabilityWeight_uniformWeight (V := FreeVal a)).1 (fun x : FreeVal a => hf1 x.val)
    simpa only [mean_const isProbabilityWeight_uniformWeight] using h
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun p _ => hf0 (a p)
  have hB1 : B ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ _p : S, (1 : ℝ) := Finset.sum_le_sum fun p _ => hf1 (a p)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
  have hdecomp : R*((Fintype.card X : ℝ)-S.card) =
      (Fintype.card X : ℝ)*mean (uniformWeight X) f-B := by
    have ht := mean_freeVal_eq_outsideMean a hSX f
    rw [InjectionChannel.outsideMean_eq,InjectionChannel.sum_eq_card_mul_mean hm] at ht
    have ht' := (eq_div_iff (InjectionChannel.denominator_pos hm).ne').mp ht
    simpa only [InjectionChannel.denominator,Fintype.card_coe] using ht'
  have hSR0 := mul_nonneg (Nat.cast_nonneg S.card (α := ℝ)) hR0
  have hSR1 := mul_le_mul_of_nonneg_left hR1 (Nat.cast_nonneg S.card (α := ℝ))
  apply abs_le.mpr
  constructor
  · have h : -(S.card : ℝ)/(Fintype.card X : ℝ) ≤ R-mean (uniformWeight X) f := by
      apply (div_le_iff₀ hn).mpr
      nlinarith only [hdecomp,hSR0,hB1]
    simpa only [neg_div] using h
  · apply (le_div_iff₀ hn).mpr
    nlinarith only [hdecomp,hSR1,hB0]

end SingletonTransfer.PrescribedInjection
