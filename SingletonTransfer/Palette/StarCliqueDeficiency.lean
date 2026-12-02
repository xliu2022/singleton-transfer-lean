module

public import SingletonTransfer.Palette.RootSectionProbability
public import SingletonTransfer.Theorems.SelectorSampling

/-!
# Data deficiency from a uniform bound on star colors

Distinct clique positions are assigned to every color of a forbidden
palette. Exact cofactor marginals and a finite union bound supply an
actual forbidden homomorphism entirely inside the target data palette,
unless the selected factor data palette is already deficient.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w z y
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} [Fintype W] [DecidableEq W]
  {α : Type z} {C : α → Type y} [∀ a, Fintype (C a)]
  {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W} {A : ∀ a, Palette 3 (C a)}

attribute [local instance] Classical.propDecidable

theorem deficient_induce_of_small_root_lines {n h : ℕ}
    (φ : Hom (pi P) T) (j : ι) (R : Finset W)
    (hdef : Deficient A (T.induce Rᶜ)) (hA : ∀ a, (A a).Rainbow)
    (hsize : ∀ a, Fintype.card (C a) ≤ h) (hhn : h ≤ n)
    {ν : ∀ i : {i // i ≠ j}, (Fin n → X i) → ℝ}
    {μ : ∀ i, X i → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → IsCompleteTuple (P i) t)
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (S : Finset (X j)) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : (h : ℝ) * ε < 1)
    (hline : ∀ x ∈ S, mass (piWeight (fun i : {i // i ≠ j} => μ i))
      (rootLineEvent φ R j x) ≤ ε) : Deficient A ((P j).induce S) := by
  classical
  intro a ⟨g⟩
  obtain ⟨e⟩ : Nonempty (C a ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using (hsize a).trans hhn)
  let bad (c : C a) (ξ : ∀ i : {i // i ≠ j}, Fin n → X i) : ℝ :=
    if φ ((Equiv.piSplitAt j X).symm ((g c).val, alignedPoint ξ (e c))) ∈ R then 1 else 0
  have hbad (c : C a) : mean (piWeight ν) (bad c) ≤ ε := by
    have he : mean (piWeight ν) (bad c) =
        mass (piWeight (fun i : {i // i ≠ j} => μ i)) (rootLineEvent φ R j (g c).val) := by
      rw [← mean_indicator]
      rw [← mean_alignedPoint hmarg (e c)]
      apply Finset.sum_congr rfl
      intro ξ _
      congr 1
      simp only [bad, indicator, mem_rootLineEvent]
    exact he.trans_le (hline (g c).val (g c).property)
  have hexpect : mean (piWeight ν) (fun ξ => ∑ c, bad c ξ) < 1 := by
    rw [mean_sum]
    calc
      _ ≤ ∑ _c : C a, ε := Finset.sum_le_sum fun c _ => hbad c
      _ = (Fintype.card (C a) : ℝ) * ε := by simp
      _ ≤ (h : ℝ) * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize a)) hε
      _ < 1 := hsmall
  obtain ⟨ξ, hξ, hcount⟩ := exists_pos_weight_of_mean_lt (isProbabilityWeight_pi hν) hexpect
  have hgood (c : C a) :
      φ ((Equiv.piSplitAt j X).symm ((g c).val, alignedPoint ξ (e c))) ∉ R := by
    intro hc
    have hs := Finset.single_le_sum (s := Finset.univ) (f := fun c => bad c ξ)
      (fun c _ => by unfold bad; split_ifs <;> norm_num) (Finset.mem_univ c)
    have he : bad c ξ = 1 := by simp only [bad, hc, ite_true]
    rw [he] at hs
    exact (not_lt_of_ge hs) hcount
  have hrows (i : {i // i ≠ j}) : IsCompleteTuple (P i) (ξ i) :=
    hcomplete i (ξ i) ((Finset.prod_ne_zero_iff.mp (ne_of_gt hξ)) i (Finset.mem_univ i))
  let f : Hom (A a) T :=
    { toFun := fun c => φ ((Equiv.piSplitAt j X).symm ((g c).val, alignedPoint ξ (e c)))
      map_tuple := by
        intro t ht
        apply φ.map_tuple
        apply mem_pi.mpr
        intro i
        by_cases hi : i = j
        · subst i
          simpa [Equiv.piSplitAt, Function.comp_def] using mem_induce.mp (g.map_tuple t ht)
        · let e' : Fin 3 ↪ Fin n := ⟨fun s => e (t s), e.injective.comp (hA a t ht)⟩
          simpa [Equiv.piSplitAt, hi, alignedPoint, e', Function.comp_def] using hrows ⟨i, hi⟩ e' }
  exact hdef a ⟨f.toInduce Rᶜ (fun c => Finset.mem_compl.mpr (hgood c))⟩

end SingletonTransfer.Palette
