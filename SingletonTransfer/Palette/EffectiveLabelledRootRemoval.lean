module

public import SingletonTransfer.Palette.EffectiveRootRepairParameters
public import SingletonTransfer.Palette.WeightedLabelledFamilyRemoval

/-! The displayed rational threshold removes every bounded invalid labelled
root pattern by actual tuple deletions, for all real probability weights. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open Regularity WeightedPartite WeightedKernel
open scoped BigOperators
universe u v w
attribute [local instance] Classical.propDecidable

/-- Exact effective removal for one bounded labelled rainbow pattern. -/
theorem effective_labelled_root_pattern_removal {h : ℕ} {L : Type u}
    (P : Palette 3 (Fin h)) (hP : P.Rainbow) (hfull : P.FullTupleSupport)
    (hne : P.tuples.Nonempty) (ℓ : Fin h → L) (q H : ℕ) (hH : h ≤ H)
    {θ : ℚ} (hθ : 0 < θ) :
    ∀ m : ℕ, ∀ μ : Fin m → ℝ, IsProbabilityWeight μ →
      ∀ Q : Palette 3 (Fin m), ∀ ρ : Fin m → L,
      labelledHomDensity P ℓ Q ρ μ ≤ (effectiveRootRepairCopyTolerance q H θ : ℝ) →
        ∃ Q₀ : Palette 3 (Fin m), Q₀.tuples ⊆ Q.tuples ∧
          labelledHomCopies P ℓ Q₀ ρ = ∅ ∧
            mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤
              (effectiveRootPatternEditBudget q H θ : ℝ) := by
  have hh : 0 < h := by
    obtain ⟨t,_ht⟩ := hne
    exact (Nat.zero_le (t 0).val).trans_lt (t 0).isLt
  let b := effectiveRootNetworkEditBudget q H θ
  have hb : 0 < b := effectiveRootNetworkEditBudget_pos q H hθ
  have hbound := effectiveBoundedTernaryRemovalModulus_le H b hh hH (unorderedPattern P hP)
  have hremove := effectiveTernaryWeightedRemovalModulus_spec (unorderedPattern P hP)
    (unorderedPattern_nonempty P hP hne) hb
  intro m μ hμ Q ρ hcopy
  let R := labelledPatternNetwork P ℓ Q ρ
  have hcopy' : copyDensity (unorderedPattern P hP) R μ ≤
      (effectiveTernaryWeightedRemovalModulus (unorderedPattern P hP) b : ℝ) := by
    rw [copyDensity_labelledPatternNetwork P hP hfull]
    exact hcopy.trans (Rat.cast_le.mpr hbound)
  obtain ⟨S,_hS,hfree,hcost⟩ := hremove m μ hμ R hcopy'
  let Q₀ := patternDelete P hP Q R S
  refine ⟨Q₀, patternDelete_subset P hP Q R S,
    labelledHomCopies_patternDelete_eq_empty P hP hfull ℓ Q ρ S hfree, ?_⟩
  have htuples : P.tuples.card ≤ H^3 := by
    calc
      _ ≤ Fintype.card (Fin 3 → Fin h) := Finset.card_le_univ _
      _ = h^3 := by simp only [Fintype.card_fun, Fintype.card_fin]
      _ ≤ H^3 := Nat.pow_le_pow_left hH 3
  have hformula : (b : ℝ)*((H : ℝ)^3+1) = (effectiveRootPatternEditBudget q H θ : ℝ) := by
    dsimp only [b, effectiveRootNetworkEditBudget]
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one]
    exact div_mul_cancel₀ _ (by positivity)
  have hle : (P.tuples.card : ℝ) ≤ (H : ℝ)^3+1 := by exact_mod_cast (htuples.trans (Nat.le_add_right _ 1))
  calc
    _ ≤ (P.tuples.card : ℝ)*editCost R S μ := mass_patternDelete_le P hP Q R S hμ
    _ ≤ (P.tuples.card : ℝ)*(b : ℝ) := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
    _ ≤ ((H : ℝ)^3+1)*(b : ℝ) := mul_le_mul_of_nonneg_right hle (Rat.cast_nonneg.mpr hb.le)
    _ = _ := by rw [mul_comm, hformula]

variable {ι : Type v} {W : ι → Type w}

theorem card_rootPatternCatalogue_le_rawSize (A : ∀ i, Palette 3 (W i)) (q H : ℕ) :
    Fintype.card (RootPatternCatalogue A q H) ≤ effectiveRootRepairRawSize q H :=
  Fintype.card_le_of_injective (fun b : RootPatternCatalogue A q H => b.val) Subtype.val_injective

/-- One computable rational threshold repairs the actual full bounded
catalogue, without deciding its semantic invalidity predicate. -/
theorem effective_labelled_root_family_removal
    (A : ∀ i, Palette 3 (W i)) (q H : ℕ) {θ : ℚ} (hθ : 0 < θ) :
    ∀ m : ℕ, ∀ μ : Fin m → ℝ, IsProbabilityWeight μ →
      ∀ Q : Palette 3 (Fin m), ∀ ρ : Fin m → Option (Fin q),
      (∀ B : RootPatternCatalogue A q H,
        labelledHomDensity B.palette B.labels Q ρ μ ≤ (effectiveRootRepairCopyTolerance q H θ : ℝ)) →
        ∃ Q₀ : Palette 3 (Fin m), Q₀.tuples ⊆ Q.tuples ∧
          (∀ B : RootPatternCatalogue A q H, labelledHomCopies B.palette B.labels Q₀ ρ = ∅) ∧
            mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤ (θ : ℝ) := by
  intro m μ hμ Q ρ hcopies
  let B := RootPatternCatalogue A q H
  have hrep (b : B) := effective_labelled_root_pattern_removal b.palette b.rainbow
    b.fullSupport b.tuples_nonempty b.labels q H b.order_le hθ m μ hμ Q ρ (hcopies b)
  choose Qᵢ hsub hfree hcost using hrep
  let Q₀ : Palette 3 (Fin m) := ⟨Q.tuples.filter fun t => ∀ i, t ∈ (Qᵢ i).tuples⟩
  refine ⟨Q₀, Finset.filter_subset _ _, ?_, ?_⟩
  · intro i
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hsubi : Q₀.tuples ⊆ (Qᵢ i).tuples := fun _ ht => (Finset.mem_filter.mp ht).2 i
    have hi := labelledHomCopies_mono i.palette i.labels ρ hsubi hf
    rw [hfree i] at hi
    exact Finset.notMem_empty _ hi
  · have hdel : Q.tuples \ Q₀.tuples ⊆ Finset.univ.biUnion (fun i => Q.tuples \ (Qᵢ i).tuples) := by
      intro t ht
      obtain ⟨htQ,ht₀⟩ := Finset.mem_sdiff.mp ht
      have hnot : ¬ ∀ i, t ∈ (Qᵢ i).tuples := fun hall => ht₀ (Finset.mem_filter.mpr ⟨htQ,hall⟩)
      push Not at hnot
      obtain ⟨i,hi⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨htQ,hi⟩⟩
    let b : ℝ := effectiveRootPatternEditBudget q H θ
    have hb : 0 < b := Rat.cast_pos.mpr (effectiveRootPatternEditBudget_pos q H hθ)
    have hn := (isProbabilityWeight_pi (fun _ : Fin 3 => hμ)).1
    have hformula : b*((effectiveRootRepairRawSize q H : ℝ)+1) = (θ : ℝ) := by
      dsimp only [b,effectiveRootPatternEditBudget]
      rw [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
      exact div_mul_cancel₀ _ (by positivity)
    have hcard : (Fintype.card B : ℝ) ≤ effectiveRootRepairRawSize q H + 1 := by
      exact_mod_cast (card_rootPatternCatalogue_le_rawSize A q H).trans (Nat.le_add_right _ 1)
    calc
      _ ≤ mass (piWeight (fun _ : Fin 3 => μ))
          (Finset.univ.biUnion (fun i => Q.tuples \ (Qᵢ i).tuples)) := mass_mono hn hdel
      _ ≤ ∑ i, mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ (Qᵢ i).tuples) := mass_biUnion_le hn Finset.univ _
      _ ≤ ∑ _i : B, b := Finset.sum_le_sum fun i _ => hcost i
      _ = (Fintype.card B : ℝ)*b := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ ((effectiveRootRepairRawSize q H : ℝ)+1)*b := mul_le_mul_of_nonneg_right hcard hb.le
      _ = (θ : ℝ) := by rw [mul_comm,hformula]

end SingletonTransfer.Palette
