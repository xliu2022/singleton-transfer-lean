module

public import SingletonTransfer.Regularity.UnarySamplingErrors

/-!
# Simultaneous selection of actual fine vertex cells

Independent representatives of the positive coarse cells simultaneously
avoid all irregular active profiles and all tiny selected cells. The
weighted total coarse/fine density error stays small. The probability
estimate uses ambient errors, not the number of product profiles.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] {J : Type v} [Fintype J] [DecidableEq J]
  {C : Type w} [Fintype C]

/-- One family of errors sampled on distinct active coarse coordinates. -/
def observedFamily (P : UnaryPartition X) (κ : ℝ)
    (g : C → (J → X) → ℝ) (σ : Fin P.size → X) : ℝ :=
  ∑ c, ∑ a ∈ P.goodProfiles J κ, (∏ i, P.labelMass (a i)) * g c (σ ∘ a)

/-- Unary errors sampled on all active coarse labels. -/
def observedUnary (P : UnaryPartition X) (κ : ℝ) (g : X → ℝ)
    (σ : Fin P.size → X) : ℝ :=
  ∑ a ∈ P.goodLabels κ, P.labelMass a * g (σ a)

theorem observedFamily_nonneg (P : UnaryPartition X) (κ : ℝ)
    (g : C → (J → X) → ℝ) (hg : ∀ c x, 0 ≤ g c x) (σ : Fin P.size → X) :
    0 ≤ P.observedFamily κ g σ :=
  Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => P.labelMass_nonneg (a i)) (hg c _)

theorem observedUnary_nonneg (P : UnaryPartition X) (κ : ℝ) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (σ : Fin P.size → X) : 0 ≤ P.observedUnary κ g σ :=
  Finset.sum_nonneg fun a _ => mul_nonneg (P.labelMass_nonneg a) (hg _)

/-- Each actual sampled error is bounded by the nonnegative family sum. -/
theorem observedFamily_entry_le (P : UnaryPartition X) (κ : ℝ)
    (g : C → (J → X) → ℝ) (hg : ∀ c x, 0 ≤ g c x) (σ : Fin P.size → X)
    (c : C) {a : J → Fin P.size} (ha : a ∈ P.goodProfiles J κ) :
    (∏ i, P.labelMass (a i)) * g c (σ ∘ a) ≤ P.observedFamily κ g σ := by
  calc
    _ ≤ ∑ b ∈ P.goodProfiles J κ, (∏ i, P.labelMass (b i)) * g c (σ ∘ b) :=
      Finset.single_le_sum
        (fun b _ => mul_nonneg (Finset.prod_nonneg fun i _ => P.labelMass_nonneg (b i))
          (hg c _)) ha
    _ ≤ _ := by
      change _ ≤ ∑ d : C, ∑ b ∈ P.goodProfiles J κ,
        (∏ i, P.labelMass (b i)) * g d (σ ∘ b)
      exact Finset.single_le_sum
        (f := fun d : C => ∑ b ∈ P.goodProfiles J κ,
          (∏ i, P.labelMass (b i)) * g d (σ ∘ b))
        (fun d _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (Finset.prod_nonneg fun i _ => P.labelMass_nonneg (b i)) (hg d _))
        (Finset.mem_univ c)

theorem observedUnary_entry_le (P : UnaryPartition X) (κ : ℝ) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (σ : Fin P.size → X) {a : Fin P.size}
    (ha : a ∈ P.goodLabels κ) :
    P.labelMass a * g (σ a) ≤ P.observedUnary κ g σ :=
  Finset.single_le_sum (fun b _ => mul_nonneg (P.labelMass_nonneg b) (hg _)) ha

variable [Nonempty X]

/-- Expected weighted family observations pay only ambient probabilities. -/
theorem mean_observedFamily_le (P : UnaryPartition X) (κ : ℝ)
    (g : C → (J → X) → ℝ) (hg : ∀ c x, 0 ≤ g c x) :
    mean (piWeight P.representativeWeight) (P.observedFamily κ g) ≤
      ∑ c, mean (uniformWeight (J → X)) (g c) := by
  change mean (piWeight P.representativeWeight)
    (fun σ => ∑ c, ∑ a ∈ P.goodProfiles J κ,
      (∏ i, P.labelMass (a i)) * g c (σ ∘ a)) ≤ _
  rw [mean_sum]
  exact Finset.sum_le_sum fun c _ => P.mean_representative_sum_le
    (P.goodProfiles J κ) (fun a ha => ((P.mem_goodProfiles κ a).mp ha).1) (g c) (hg c)

theorem mean_observedUnary_le (P : UnaryPartition X) (κ : ℝ) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    mean (piWeight P.representativeWeight) (P.observedUnary κ g) ≤
      mean (uniformWeight X) g :=
  P.mean_representative_unary_sum_le (P.goodLabels κ) g hg

/-- A positive-weight representative tuple uses a positive law in every
coordinate, including coordinates not used by any template clause. -/
theorem representativeWeight_pos_of_pi_pos (P : UnaryPartition X)
    {σ : Fin P.size → X} (hσ : 0 < piWeight P.representativeWeight σ)
    (a : Fin P.size) : 0 < P.representativeWeight a (σ a) := by
  have hne : P.representativeWeight a (σ a) ≠ 0 := by
    intro hz
    exact hσ.ne' (Finset.prod_eq_zero (Finset.mem_univ a) hz)
  exact lt_of_le_of_ne ((P.isProbabilityWeight_representativeWeight a).1 (σ a)) (Ne.symm hne)

/-- All selected active cells are large and all selected active product
profiles are relatively rectangle-regular, with small total density error.
Every quantitative assumption is on actual finite masses and energies. -/
theorem exists_representatives (P Q : UnaryPartition X) (hQP : Q.Refines P)
    (E : C → Finset (J → X)) {κ α β δ η : ℝ}
    (hκ : 0 < κ) (hα : 0 ≤ α) (hβ : 0 < β) (hη : 0 ≤ η)
    (hgap : Q.familyEnergy E - P.familyEnergy E ≤ η ^ 2)
    (hbad : ∀ c, Q.badMass (E c) δ ≤ δ)
    (hbudget : (Fintype.card C : ℝ) * η / β +
      (Fintype.card C : ℝ) * δ / κ ^ Fintype.card J + (Q.size : ℝ) * α / κ < 1) :
    ∃ σ : Fin P.size → X,
      (∀ a ∈ P.goodLabels κ, P.label (σ a) = a) ∧
      (∀ a ∈ P.goodLabels κ, α ≤ Q.labelMass (Q.label (σ a))) ∧
      (∀ c a, a ∈ P.goodProfiles J κ →
        RegularOn (E c) (labelCell (Q.profile J) (Q.profile J (σ ∘ a)))
          RectangleTest (relativeDensity (E c)
            (labelCell (Q.profile J) (Q.profile J (σ ∘ a)))) δ) ∧
      P.observedFamily κ (fun c => densityChange P Q (E c)) σ < β := by
  let A := P.observedFamily κ (fun c => densityChange P Q (E c))
  let B := P.observedFamily κ (fun c => Q.irregularValue (E c) δ)
  let D := P.observedUnary κ (Q.smallCellValue α)
  have hA0 σ : 0 ≤ A σ := P.observedFamily_nonneg κ _ (fun c => densityChange_nonneg P Q (E c)) σ
  have hB0 σ : 0 ≤ B σ := P.observedFamily_nonneg κ _ (fun c => Q.irregularValue_nonneg (E c) δ) σ
  have hD0 σ : 0 ≤ D σ := P.observedUnary_nonneg κ _ (Q.smallCellValue_nonneg α) σ
  have hA : mean (piWeight P.representativeWeight) A ≤ (Fintype.card C : ℝ) * η :=
    (P.mean_observedFamily_le κ _ (fun c => densityChange_nonneg P Q (E c))).trans
      (hQP.sum_mean_densityChange_le E hη hgap)
  have hB : mean (piWeight P.representativeWeight) B ≤ (Fintype.card C : ℝ) * δ := by
    calc
      _ ≤ ∑ c, mean (uniformWeight (J → X)) (Q.irregularValue (E c) δ) :=
        P.mean_observedFamily_le κ _ (fun c => Q.irregularValue_nonneg (E c) δ)
      _ = ∑ c, Q.badMass (E c) δ := Finset.sum_congr rfl fun c _ => Q.mean_irregularValue (E c) δ
      _ ≤ ∑ _c : C, δ := Finset.sum_le_sum fun c _ => hbad c
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hD : mean (piWeight P.representativeWeight) D ≤ (Q.size : ℝ) * α :=
    (P.mean_observedUnary_le κ _ (Q.smallCellValue_nonneg α)).trans (Q.mean_smallCellValue_le hα)
  have hpow : 0 < κ ^ Fintype.card J := pow_pos hκ _
  have hmean : mean (piWeight P.representativeWeight)
      (fun σ => A σ / β + B σ / κ ^ Fintype.card J + D σ / κ) < 1 := by
    simp only [div_eq_mul_inv, mean_add, mean_mul_const]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hβ.le))
      (mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr hpow.le)))
      (mul_le_mul_of_nonneg_right hD (inv_nonneg.mpr hκ.le))).trans_lt hbudget
  obtain ⟨σ, hσ, hscore⟩ := exists_pos_weight_of_mean_lt
    (isProbabilityWeight_pi P.isProbabilityWeight_representativeWeight) hmean
  have hA' : A σ < β := by
    have h := div_nonneg (hB0 σ) hpow.le
    have h' := div_nonneg (hD0 σ) hκ.le
    exact (div_lt_one hβ).mp (by linarith only [hscore, h, h'])
  have hB' : B σ < κ ^ Fintype.card J := by
    have h := div_nonneg (hA0 σ) hβ.le
    have h' := div_nonneg (hD0 σ) hκ.le
    exact (div_lt_one hpow).mp (by linarith only [hscore, h, h'])
  have hD' : D σ < κ := by
    have h := div_nonneg (hA0 σ) hβ.le
    have h' := div_nonneg (hB0 σ) hpow.le
    exact (div_lt_one hκ).mp (by linarith only [hscore, h, h'])
  refine ⟨σ, ?_, ?_, ?_, hA'⟩
  · intro a ha
    exact P.label_eq_of_representativeWeight_pos a
      (hκ.trans_le ((P.mem_goodLabels κ a).mp ha))
      (P.representativeWeight_pos_of_pi_pos hσ a)
  · intro a ha
    by_contra hsmall
    have hs : Q.smallCellValue α (σ a) = 1 := by
      simp only [smallCellValue, lt_of_not_ge hsmall, ite_true]
    have he := P.observedUnary_entry_le κ _ (Q.smallCellValue_nonneg α) σ ha
    rw [hs, mul_one] at he
    exact (not_lt_of_ge (((P.mem_goodLabels κ a).mp ha).trans he)) hD'
  · intro c a ha
    by_contra hreg
    have hb : Q.profile J (σ ∘ a) ∈ Q.badProfiles (E c) δ :=
      (Q.mem_badProfiles (E c) δ _).mpr hreg
    have hi : Q.irregularValue (E c) δ (σ ∘ a) = 1 := by
      simp only [irregularValue, hb, ite_true]
    have he := P.observedFamily_entry_le κ _
      (fun c => Q.irregularValue_nonneg (E c) δ) σ c ha
    rw [hi, mul_one] at he
    exact (not_lt_of_ge ((P.goodProfile_weight_ge hκ.le ha).trans he)) hB'

end SingletonTransfer.Regularity.UnaryPartition
