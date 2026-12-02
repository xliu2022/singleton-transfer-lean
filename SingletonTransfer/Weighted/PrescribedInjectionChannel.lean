module

public import SingletonTransfer.Weighted.PrescribedInjection

/-! The centered channel on actual unused values, with the uniform pin-count bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling

universe u v w
attribute [local instance] Classical.propDecidable
variable {P : Type u} {X : Type v} {J : Type w}
  [Fintype P] [Fintype X] [Fintype J] [DecidableEq P] [DecidableEq X]
  {S : Finset P} (a : S ↪ X)

omit [Fintype P] [DecidableEq P] in
theorem freeVal_anchor_room {k : ℕ} (hn : 0 < Fintype.card X)
    (hS : S.card ≤ k) (hJ : Fintype.card J ≤ k) (hnk : 4*k ≤ Fintype.card X) :
    Fintype.card J < Fintype.card (FreeVal a) := by
  rw [card_freeVal]
  omega

omit [Fintype P] [DecidableEq P] in
theorem channel_error_le {k : ℕ} (hn : 0 < Fintype.card X)
    (hS : S.card ≤ k) (hJ : Fintype.card J ≤ k) (hnk : 4*k ≤ Fintype.card X) :
    InjectionChannel.error J (FreeVal a) ≤ 2*(k : ℝ)/Fintype.card X := by
  have hroom := freeVal_anchor_room a hn hS hJ hnk
  have hden := InjectionChannel.denominator_pos hroom
  have hnR : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr hn
  have hsle : S.card ≤ Fintype.card X := by omega
  have hjR : (Fintype.card J : ℝ) ≤ k := by exact_mod_cast hJ
  have hsR : (S.card : ℝ) ≤ k := by exact_mod_cast hS
  have hnkR : 4*(k : ℝ) ≤ Fintype.card X := by exact_mod_cast hnk
  unfold InjectionChannel.error
  apply (div_le_div_iff₀ hden hnR).mpr
  unfold InjectionChannel.denominator
  rw [card_freeVal,Nat.cast_sub hsle]
  have hleft := mul_le_mul_of_nonneg_right hjR hnR.le
  have hright : 0 ≤ (k : ℝ)*((Fintype.card X : ℝ)-2*S.card-2*Fintype.card J) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hnkR,hsR,hjR])
  nlinarith only [hleft,hright]

omit [Fintype P] [DecidableEq P] in
theorem channel_meanZeroBound {k : ℕ} (hn : 0 < Fintype.card X)
    (hS : S.card ≤ k) (hJ : Fintype.card J ≤ k) (hnk : 4*k ≤ Fintype.card X) :
    WeightedChannel.MeanZeroBound (uniformWeight (FreeVal a))
      (uniformWeight (J ↪ FreeVal a)) (InjectionChannel.kernel (J := J))
        (2*(k : ℝ)/Fintype.card X) := by
  have hroom := freeVal_anchor_room a hn hS hJ hnk
  let : Nonempty (FreeVal a) := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hroom)
  exact (InjectionChannel.meanZeroBound hroom).mono
    isProbabilityWeight_uniformWeight.1 (InjectionChannel.error_nonneg hroom)
    (channel_error_le a hn hS hJ hnk)

end SingletonTransfer.PrescribedInjection
