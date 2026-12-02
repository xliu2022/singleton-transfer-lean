module

public import SingletonTransfer.Density.SamplingPrefixConditional
public import SingletonTransfer.Density.SamplingBoundedProbability

/-! # Conditional sampling bounds for bounded weighted prefix systems -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SamplingProbability

open Finset
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} {V : Type w}
  [Fintype I] [Fintype J] [Fintype V] [Nonempty V]

def outsideWeight (e : I ↪ J) (f : J → V) (w : (I → V) → V → ℝ) : ℝ :=
  ∑ j : Remaining e, w (f ∘ e) (f j.val)

theorem finiteProb_deficient_weighted_prefix
    (w : (I → V) → V → ℝ) (hw : ∀ x v, w x v ∈ Set.Icc (0 : ℝ) 1)
    (P : (I → V) → Prop) (e : I ↪ J)
    {a ε : ℝ} (ha1 : a ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 4*((Fintype.card I : ℝ)+1)/ε ≤ Fintype.card J)
    (hA : ∀ x, P x → a ≤ finiteMean (w x)) :
    finiteProb (fun f : J → V => P (f ∘ e) ∧
      outsideWeight e f w < (a-ε)*Fintype.card J) ≤
        Real.exp (-ε^2*(Fintype.card J : ℝ)/2) := by
  classical
  let Q : (I → V) → (Remaining e → V) → Prop := fun x g => P x ∧
    (∑ j, w x (g j)) < (a-ε)*Fintype.card J
  have hrest : (Fintype.card (Remaining e) : ℝ) =
      (Fintype.card J : ℝ)-Fintype.card I := by
    rw [remaining_card, Nat.cast_sub (Fintype.card_le_of_embedding e)]
  have he := finiteProb_equiv (splitInjection (V := V) e)
    (fun z : (I → V) × (Remaining e → V) => Q z.1 z.2)
  change finiteProb (fun f : J → V => P (f ∘ e) ∧
    outsideWeight e f w < (a-ε)*Fintype.card J) = _ at he
  rw [he]
  apply finiteProb_prod_le Q
  intro x
  by_cases hx : P x
  · have hmono : finiteProb (Q x) ≤ finiteProb (fun g : Remaining e → V =>
        ε*(Fintype.card J : ℝ)/2 ≤ (Fintype.card (Remaining e) : ℝ)*finiteMean (w x) -
          ∑ j, w x (g j)) := by
      apply finiteProb_mono
      intro g hg
      rw [hrest]
      exact SamplingBounds.prefix_mean_margin ha1 (hA x hx) (Nat.cast_nonneg _)
        hε hε1 hm hg.2
    have htail := finiteProb_weights_lower_tail (ι := Remaining e) (w x) (hw x)
      (show 0 ≤ ε*(Fintype.card J : ℝ)/2 by positivity)
    rw [hrest] at hmono htail
    exact hmono.trans (htail.trans
      (SamplingBounds.prefix_tail_exponent (Nat.cast_nonneg _) hε hε1 hm))
  · simp only [Q, hx, false_and, finiteProb, filter_false, card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

end SingletonTransfer.SamplingProbability
