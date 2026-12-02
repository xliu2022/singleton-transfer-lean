module

public import SingletonTransfer.Weighted.PrescribedInjectionVariation
public import SingletonTransfer.Weighted.VariationDistance
public import SingletonTransfer.Weighted.FixedProductWeight

/-! # Actual law distances for each prescribed-injection position -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling

universe u v

variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P} (a : S ↪ X)

omit [Fintype P] [DecidableEq P] in
theorem lawDistance_freeVal_uniform_le (hSX : S.card < Fintype.card X) :
    lawDistance
        (Palette.pushWeight (Subtype.val : FreeVal a → X) (uniformWeight (FreeVal a)))
        (uniformWeight X) ≤ 2 * ((S.card : ℝ) / Fintype.card X) := by
  let : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hSX)
  let : Nonempty (FreeVal a) := Fintype.card_pos_iff.mp (by rw [card_freeVal]; omega)
  apply lawDistance_le_two_mul_of_unit_tests
    (isProbabilityWeight_uniformWeight.pushWeight _) isProbabilityWeight_uniformWeight
  intro f hf0 hf1
  rw [mean_pushWeight]
  exact mean_freeVal_sub_uniform_abs_le a hSX f hf0 hf1

def marginal (p : P) : X → ℝ :=
  Palette.pushWeight (fun e : Completions a => e.val p) (uniformWeight (Completions a))

theorem marginal_probability (hPX : Fintype.card P ≤ Fintype.card X) (p : P) :
    Palette.IsProbabilityWeight (marginal a p) := by
  let : Nonempty (Completions a) := nonempty_completions a hPX
  exact isProbabilityWeight_uniformWeight.pushWeight _

theorem marginal_fixed (hPX : Fintype.card P ≤ Fintype.card X) (p : S) :
    marginal a p.val = pointWeight (a p) := by
  funext x
  let f : X → ℝ := fun y => if y = x then 1 else 0
  have h : mean (marginal a p.val) f = f (a p) := by
    rw [marginal, mean_pushWeight]
    exact mean_fixed a hPX p f
  simpa [mean, f, pointWeight, eq_comm] using h

theorem marginal_free (hPX : Fintype.card P ≤ Fintype.card X) (p : FreePos S) :
    marginal a p.val =
      Palette.pushWeight (Subtype.val : FreeVal a → X) (uniformWeight (FreeVal a)) :=
  pushWeight_free a hPX p

theorem marginal_free_distance (hPX : Fintype.card P ≤ Fintype.card X)
    (p : FreePos S) :
    lawDistance (marginal a p.val) (uniformWeight X) ≤
      2 * ((S.card : ℝ) / Fintype.card X) := by
  have hSX : S.card < Fintype.card X := by
    have hpos : 0 < Fintype.card (FreePos S) := Fintype.card_pos_iff.mpr ⟨p⟩
    rw [card_freePos] at hpos
    omega
  rw [marginal_free a hPX p]
  exact lawDistance_freeVal_uniform_le a hSX

end SingletonTransfer.PrescribedInjection
