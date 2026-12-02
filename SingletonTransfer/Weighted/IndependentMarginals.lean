module

public import SingletonTransfer.Weighted.AlignedSampling
public import SingletonTransfer.Weighted.BoxMean
public import Mathlib.Logic.Equiv.Set

/-!
# Actual marginals and collisions for independent unequal distributions

Every coordinate retains its own probability law. Restriction to distinct
positions has exactly the corresponding product law. A union bound charges
collisions to the largest actual atom, without requiring identical laws.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} {V : Type w}
  [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J]

/-- The product marginal at any distinct list of positions is exact. -/
theorem mean_restrict_injective (μ : I → V → ℝ)
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (t : J → I) (ht : Function.Injective t) (g : (J → V) → ℝ) :
    mean (piWeight μ) (fun f => g (f ∘ t)) =
      mean (piWeight (fun j => μ (t j))) g := by
  classical
  let C := {i : I // i ∉ Set.range t}
  let E : J ⊕ C ≃ I :=
    ((Equiv.ofInjective t ht).sumCongr (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range t))
  let F : (I → V) ≃ (J → V) × (C → V) :=
    (Equiv.arrowCongr E.symm (Equiv.refl V)).trans
      (Equiv.sumArrowEquivProdArrow J C V)
  have hprod (f : I → V) : piWeight μ f =
      piWeight (fun j => μ (t j)) (f ∘ t) * piWeight (fun j : C => μ j.val) (fun j => f j.val) := by
    unfold piWeight
    rw [← E.prod_comp (fun i => μ i (f i)), Fintype.prod_sum_type]
    rfl
  have hsum : mean (piWeight μ) (fun f => g (f ∘ t)) =
      ∑ p : (J → V) × (C → V),
        (piWeight (fun j => μ (t j)) p.1 * piWeight (fun j : C => μ j.val) p.2) * g p.1 := by
    apply Fintype.sum_equiv F
    intro f
    change piWeight μ f * g (f ∘ t) =
      (piWeight (fun j => μ (t j)) (f ∘ t) *
        piWeight (fun j : C => μ j.val) (fun j => f j.val)) * g (f ∘ t)
    rw [hprod]
  rw [hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have hc := (isProbabilityWeight_pi (fun j : C => hμ j.val)).2
  simp only [mul_right_comm, ← Finset.mul_sum, hc, mul_one]

omit [Fintype J] [DecidableEq J] in
/-- The collision probability of two different positions is at most any
common bound on the atoms of the second position. -/
theorem mean_pair_collision_le (μ : I → V → ℝ)
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (i j : I) (hji : j ≠ i) {B : ℝ} (hmax : ∀ v, μ j v ≤ B) :
    mean (piWeight μ) (fun f => if f i = f j then (1 : ℝ) else 0) ≤ B := by
  rw [mean_pi_split μ _ i]
  have heq (a : V) :
      mean (piWeight (fun z : {z // z ≠ i} => μ z.val))
        (fun z => if ((Equiv.piSplitAt i (fun _ => V)).symm (a, z)) i =
          ((Equiv.piSplitAt i (fun _ => V)).symm (a, z)) j then (1 : ℝ) else 0) = μ j a := by
    have hv (z : {z // z ≠ i} → V) :
        ((Equiv.piSplitAt i (fun _ => V)).symm (a, z)) i = a ∧
        ((Equiv.piSplitAt i (fun _ => V)).symm (a, z)) j = z ⟨j, hji⟩ := by
      simp [Equiv.piSplitAt_symm_apply, hji]
    simp_rw [(hv _).1, (hv _).2]
    rw [mean_coordinate_lift (fun z : {z // z ≠ i} => hμ z.val) ⟨j, hji⟩
      (fun v : V => if a = v then (1 : ℝ) else 0)]
    simp [mean]
  simp_rw [heq]
  exact (mean_mono (hμ i).1 hmax).trans_eq (mean_const (hμ i) B)

omit [Fintype J] [DecidableEq J] in
/-- The actual birthday union bound for independent nonidentical laws.
The deliberately coarse square coefficient avoids any order on positions. -/
theorem mean_noninjective_unequal_le (μ : I → V → ℝ)
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {B : ℝ} (hB : 0 ≤ B) (hmax : ∀ i v, μ i v ≤ B) :
    mean (piWeight μ) (fun f => if Function.Injective f then (0 : ℝ) else 1) ≤
      (Fintype.card I : ℝ) ^ 2 * B := by
  let b (f : I → V) (i j : I) : ℝ := if i ≠ j ∧ f i = f j then 1 else 0
  have hb (f : I → V) (i j : I) : 0 ≤ b f i j := by
    dsimp only [b]
    split_ifs <;> norm_num
  have hpoint (f : I → V) : (if Function.Injective f then (0 : ℝ) else 1) ≤
      ∑ i, ∑ j, b f i j := by
    by_cases hf : Function.Injective f
    · simp only [hf, ite_true]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb f i j
    · rw [ite_eq_right hf]
      obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hf
      have hs := (Finset.single_le_sum (fun j _ => hb f i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hb f i j)
          (Finset.mem_univ i))
      have hentry : b f i j = 1 := ite_eq_left ⟨hne, heq⟩
      rw [hentry] at hs
      exact hs
  have hpair (i j : I) : mean (piWeight μ) (fun f => b f i j) ≤ B := by
    by_cases hij : i = j
    · subst j
      simpa only [b, ne_eq, not_true_eq_false, false_and, ite_false,
        mean_const (isProbabilityWeight_pi hμ)] using hB
    · simpa only [b, ne_eq, hij, not_false_eq_true, true_and] using mean_pair_collision_le μ hμ i j (Ne.symm hij) (hmax j)
  calc
    _ ≤ mean (piWeight μ) (fun f => ∑ i, ∑ j, b f i j) :=
      mean_mono (isProbabilityWeight_pi hμ).1 hpoint
    _ = ∑ i, ∑ j, mean (piWeight μ) (fun f => b f i j) := by
      rw [mean_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mean_sum]
    _ ≤ ∑ _i : I, ∑ _j : I, B :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end SingletonTransfer.WeightedKernel
