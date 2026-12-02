module

public import SingletonTransfer.Weighted.InjectionChannelContraction

/-! # A pointwise bound for actual punctured injection laws -/

@[expose] public section

namespace SingletonTransfer.InjectionChannel

universe u v

theorem kernel_le_two {J : Type u} {X : Type v} [Fintype J] [Fintype X] [DecidableEq X]
    (hm : Fintype.card J < Fintype.card X)
    (hlarge : 2 * Fintype.card J ≤ Fintype.card X) (a : J ↪ X) (x : X) :
    kernel a x ≤ 2 := by
  unfold kernel
  split_ifs
  · apply (div_le_iff₀ (denominator_pos hm)).mpr
    have hlarge' : (2 : ℝ) * Fintype.card J ≤ Fintype.card X := by exact_mod_cast hlarge
    unfold denominator
    linarith
  · norm_num

end SingletonTransfer.InjectionChannel
