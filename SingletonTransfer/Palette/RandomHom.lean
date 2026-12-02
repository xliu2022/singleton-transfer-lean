module

public import SingletonTransfer.Palette.Lagrangian
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Set

/-!
# Independent color assignments and the forbidden-palette gap

All probability calculations are finite sums of products. An injective source
tuple has exactly the palette polynomial as its allowed-image probability;
the remaining source colors, including isolated colors, contribute total mass
one. A union bound then gives a uniform gap below one for a hom-free target.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

section Marginals
variable [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] in
/-- Independent assignments have total mass one, for any finite source type. -/
theorem sum_independent_assignment_weight {w : V → ℝ} (hw : IsProbabilityWeight w) :
    (∑ f : W → V, ∏ x, w (f x)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hw.2]

omit [DecidableEq V] in
/-- Restricting independent assignments to distinct source colors gives the
same product weights on the selected coordinates. -/
theorem sum_injective_restriction_weight {w : V → ℝ} (hw : IsProbabilityWeight w)
    (t : Fin k → W) (ht : Function.Injective t) (g : (Fin k → V) → ℝ) :
    (∑ f : W → V, g (f ∘ t) * ∏ x, w (f x)) =
      ∑ a : Fin k → V, g a * ∏ i, w (a i) := by
  classical
  let C := {x : W // x ∉ Set.range t}
  let E : Fin k ⊕ C ≃ W :=
    ((Equiv.ofInjective t ht).sumCongr (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range t))
  let F : (W → V) ≃ (Fin k → V) × (C → V) :=
    (Equiv.arrowCongr E.symm (Equiv.refl V)).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) C V)
  have hprod (f : W → V) :
      (∏ x, w (f x)) = (∏ i, w (f (t i))) * ∏ x : C, w (f x.val) := by
    rw [← E.prod_comp (fun x => w (f x)), Fintype.prod_sum_type]
    rfl
  have hsum : (∑ f : W → V, g (f ∘ t) * ∏ x, w (f x)) =
      ∑ p : (Fin k → V) × (C → V),
        g p.1 * ((∏ i, w (p.1 i)) * ∏ x, w (p.2 x)) := by
    apply Fintype.sum_equiv F
    intro f
    change g (f ∘ t) * (∏ x, w (f x)) =
      g (f ∘ t) * ((∏ i, w (f (t i))) * ∏ x : C, w (f x.val))
    rw [hprod]
  rw [hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← mul_assoc]
  rw [← Finset.mul_sum, sum_independent_assignment_weight hw]
  exact mul_one _

/-- A rainbow source tuple lands in the target relation with probability equal
to the target's weighted value. -/
theorem sum_allowed_restriction_weight (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (t : Fin k → W) (ht : Function.Injective t) :
    (∑ f : W → V, if f ∘ t ∈ P.tuples then ∏ x, w (f x) else 0) =
      weightedValue P w := by
  classical
  have h := sum_injective_restriction_weight hw t ht
    (fun a => if a ∈ P.tuples then 1 else 0)
  simpa [ite_mul, weightedValue] using h

/-- The probability that a rainbow source tuple fails to land in the target. -/
theorem sum_forbidden_restriction_weight (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (t : Fin k → W) (ht : Function.Injective t) :
    (∑ f : W → V, if f ∘ t ∉ P.tuples then ∏ x, w (f x) else 0) =
      1 - weightedValue P w := by
  classical
  have hsplit :
      (∑ f : W → V, if f ∘ t ∉ P.tuples then ∏ x, w (f x) else 0) +
      (∑ f : W → V, if f ∘ t ∈ P.tuples then ∏ x, w (f x) else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_independent_assignment_weight (W := W) hw]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f ∘ t ∈ P.tuples <;> simp [hf]
  rw [sum_allowed_restriction_weight P hw t ht] at hsplit
  linarith

end Marginals

/-- If no assignment is a homomorphism, the sum of the tuple-failure
probabilities is at least one. -/
theorem HomFree.one_le_card_mul_missing_weight {A : Palette k W} {P : Palette k V}
    (hP : P.HomFree A) (hA : A.Rainbow) {w : V → ℝ} (hw : IsProbabilityWeight w) :
    1 ≤ (A.tuples.card : ℝ) * (1 - weightedValue P w) := by
  classical
  let b (f : W → V) (t : Fin k → W) : ℝ :=
    if f ∘ t ∉ P.tuples then ∏ x, w (f x) else 0
  have hb (f : W → V) (t : Fin k → W) : 0 ≤ b f t := by
    dsimp [b]
    split
    · exact Finset.prod_nonneg fun x _ => hw.1 (f x)
    · exact le_rfl
  have hbad (f : W → V) : ∃ t ∈ A.tuples, f ∘ t ∉ P.tuples := by
    by_contra hn
    apply hP
    refine ⟨⟨f, ?_⟩⟩
    intro t ht
    by_contra hf
    exact hn ⟨t, ht, hf⟩
  have hunion (f : W → V) : (∏ x, w (f x)) ≤ ∑ t ∈ A.tuples, b f t := by
    obtain ⟨t, ht, hf⟩ := hbad f
    have hs := Finset.single_le_sum (fun a _ => hb f a) ht
    simpa only [b, ite_eq_left hf] using hs
  calc
    1 = ∑ f : W → V, ∏ x, w (f x) := (sum_independent_assignment_weight hw).symm
    _ ≤ ∑ f : W → V, ∑ t ∈ A.tuples, b f t :=
      Finset.sum_le_sum fun f _ => hunion f
    _ = ∑ t ∈ A.tuples, ∑ f : W → V, b f t := Finset.sum_comm
    _ = ∑ _t ∈ A.tuples, (1 - weightedValue P w) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact sum_forbidden_restriction_weight P hw t (hA t ht)
    _ = (A.tuples.card : ℝ) * (1 - weightedValue P w) := by simp [mul_sub]

/-- The finite union bound produces an actual homomorphism. -/
theorem exists_hom_of_card_mul_missing_weight_lt_one {A : Palette k W} {P : Palette k V}
    (hA : A.Rainbow) {w : V → ℝ} (hw : IsProbabilityWeight w)
    (h : (A.tuples.card : ℝ) * (1 - weightedValue P w) < 1) :
    Nonempty (Hom A P) := by
  by_contra hP
  exact (not_lt_of_ge (HomFree.one_le_card_mul_missing_weight hP hA hw)) h

/-- A nonempty rainbow forbidden palette gives an explicit gap for every
probability weighting of a hom-free target. -/
theorem HomFree.weightedValue_le_one_sub_inv_card {A : Palette k W} {P : Palette k V}
    (hP : P.HomFree A) (hA : A.Rainbow) (hne : A.tuples.Nonempty)
    {w : V → ℝ} (hw : IsProbabilityWeight w) :
    weightedValue P w ≤ 1 - 1 / (A.tuples.card : ℝ) := by
  have hm : (0 : ℝ) < A.tuples.card := by exact_mod_cast hne.card_pos
  have h := hP.one_le_card_mul_missing_weight hA hw
  have hd : 1 / (A.tuples.card : ℝ) ≤ 1 - weightedValue P w :=
    (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using h)
  linarith

/-- The same gap is uniform over all finite hom-free targets, including the
empty color type. -/
theorem HomFree.lagrangian_le_one_sub_inv_card {A : Palette k W} {P : Palette k V}
    (hP : P.HomFree A) (hA : A.Rainbow) (hne : A.tuples.Nonempty) :
    lagrangian P ≤ 1 - 1 / (A.tuples.card : ℝ) := by
  have hm : (1 : ℝ) ≤ A.tuples.card := by exact_mod_cast hne.card_pos
  have hbound : 0 ≤ 1 - 1 / (A.tuples.card : ℝ) := by
    have hi : 1 / (A.tuples.card : ℝ) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one hm)).mpr hm
    linarith
  exact lagrangian_le P hbound fun _ hw => hP.weightedValue_le_one_sub_inv_card hA hne hw

end SingletonTransfer.Palette
