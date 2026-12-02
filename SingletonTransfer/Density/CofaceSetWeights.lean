module

public import SingletonTransfer.Density.FacePrefixAveraging
public import SingletonTransfer.Density.SamplingWeightedPrefixExistence

/-! # Bounded sampling weights for one coface system and a finite set family -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SamplingProbability

open Finset TestSystem FacePrefixAveraging
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {J : Type v} [Fintype J]

def cofaceSetWeights (f₀ : Fin k) (w : Finset I → ℝ) (sets : J → Finset I) :
    Option J → (OtherPositions f₀ → I) → I → ℝ := fun j x v =>
  match j with
  | none => if Function.Injective x then w (insert v (KGraph.prefixEdge f₀ x)) else 1
  | some j => if v ∈ sets j then 1 else 0

def cofaceSetGood (f₀ : Fin k) (b : Face k I → ℝ) (γ : ℝ) :
    Option J → (OtherPositions f₀ → I) → Prop := fun j x =>
  match j with
  | none => Function.Injective x → prefixMean b f₀ x ≤ γ
  | some _ => True

omit [Fintype I] [Nonempty I] [Fintype J] in
theorem cofaceSetWeights_mem (f₀ : Fin k) (w : Finset I → ℝ)
    (hw : ∀ X, w X ∈ Set.Icc (0 : ℝ) 1) (sets : J → Finset I) :
    ∀ j x v, cofaceSetWeights f₀ w sets j x v ∈ Set.Icc (0 : ℝ) 1 := by
  intro j x v
  cases j with
  | none => dsimp only [cofaceSetWeights]; split_ifs; exact hw _; exact ⟨by norm_num, le_rfl⟩
  | some j => dsimp only [cofaceSetWeights]; split_ifs <;> norm_num

omit [Fintype J] in
theorem cofaceSetWeights_mean (f₀ : Fin k) (w : Finset I → ℝ)
    (b : Face k I → ℝ) (sets : J → Finset I) {a γ : ℝ} (ha : a ≤ 1)
    (hgood : ∀ x : OtherPositions f₀ → I, Function.Injective x → prefixMean b f₀ x ≤ γ →
      a ≤ finiteMean (fun v => w (insert v (KGraph.prefixEdge f₀ x))))
    (hsets : ∀ j, a * Fintype.card I ≤ ((sets j).card : ℝ)) :
    ∀ j x, cofaceSetGood f₀ b γ j x → a ≤ finiteMean (cofaceSetWeights f₀ w sets j x) := by
  intro j x hx
  cases j with
  | none =>
    change a ≤ finiteMean (fun v =>
      if Function.Injective x then w (insert v (KGraph.prefixEdge f₀ x)) else 1)
    by_cases hi : Function.Injective x
    · simpa only [hi, ite_true] using hgood x hi (hx hi)
    · have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simpa only [hi, ite_false, finiteMean, sum_const, card_univ,
        nsmul_eq_mul, mul_one, div_self hcard] using ha
  | some j =>
    have he : finiteMean (cofaceSetWeights f₀ w sets (some j) x) =
        (sets j).card / (Fintype.card I : ℝ) := by
      simp only [cofaceSetWeights, finiteMean]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      simp only [filter_mem_eq_inter, univ_inter]
    rw [he]
    exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (hsets j)

omit [Fintype J] in
theorem cofaceSetGood_failure (f₀ : Fin k) (b : Face k I → ℝ)
    (hb : ∀ E, 0 ≤ b E) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hbad : (∑ E, b E) ≤ β * Fintype.card (Face k I)) :
    ∀ j : Option J, finiteProb (fun x => ¬ cofaceSetGood f₀ b γ j x) ≤ β / γ := by
  intro j
  cases j with
  | none =>
    have hmono := finiteProb_mono (P := fun x : OtherPositions f₀ → I =>
      ¬ (Function.Injective x → prefixMean b f₀ x ≤ γ))
      (Q := fun x => γ < prefixMean b f₀ x)
      (fun x hx => lt_of_not_ge (fun h => hx (fun _ => h)))
    have h := hmono.trans (finiteProb_bad_prefixMean_le b hb f₀ hβ hγ hbad)
    convert h using 1
    exact finiteProb_instances _ _ _ _ _
  | some j =>
    simp only [cofaceSetGood, not_true_eq_false, finiteProb, filter_false, card_empty,
      Nat.cast_zero, zero_div]
    exact div_nonneg hβ hγ.le

theorem exists_raw_coface_set_sample
    (f₀ : Fin k) (w : Finset I → ℝ) (hw : ∀ X, w X ∈ Set.Icc (0 : ℝ) 1)
    (b : Face k I → ℝ) (hb : ∀ E, 0 ≤ b E) (sets : J → Finset I)
    (m : ℕ) {a ε β γ : ℝ}
    (ha : a ≤ 1) (hε : 0 < ε) (hεone : ε ≤ 1) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hm : 4 * ((k - 1 : ℕ) + 1 : ℝ) / ε ≤ m)
    (hbad : (∑ E, b E) ≤ β * Fintype.card (Face k I))
    (hgood : ∀ x : OtherPositions f₀ → I, Function.Injective x → prefixMean b f₀ x ≤ γ →
      a ≤ finiteMean (fun v => w (insert v (KGraph.prefixEdge f₀ x))))
    (hsets : ∀ j, a * Fintype.card I ≤ ((sets j).card : ℝ))
    (hbudget : (m : ℝ) ^ 2 / Fintype.card I +
      ((Fintype.card J : ℝ) + 1) * (m : ℝ) ^ (k - 1) *
        (β / γ + Real.exp (-ε ^ 2 * (m : ℝ) / 2)) < 1) :
    ∃ g : Fin m ↪ I, ∀ j (e : OtherPositions f₀ ↪ Fin m),
      (a - ε) * m ≤ outsideWeight e g (cofaceSetWeights f₀ w sets j) := by
  refine exists_injective_weighted_prefix_sample (I := OtherPositions f₀) (T := Option J) (V := I)
    (a := a) (ε := ε) (δ := β / γ) (cofaceSetWeights f₀ w sets)
    (cofaceSetWeights_mem f₀ w hw sets) (cofaceSetGood f₀ b γ) m ha hε hεone
    (div_nonneg hβ hγ.le) (by simpa only [card_otherPositions] using hm)
    (cofaceSetWeights_mean f₀ w b sets ha hgood hsets)
    ?_ (by simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one, card_otherPositions] using hbudget)
  intro j
  have h := cofaceSetGood_failure (J := J) f₀ b hb hβ hγ hbad j
  convert h using 1
  exact finiteProb_instances _ _ _ _ _

end SingletonTransfer.SamplingProbability
