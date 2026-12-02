module

public import SingletonTransfer.Palette.GuardEmpiricalDegree
public import SingletonTransfer.Palette.AverageCoordinateDegree

/-! Empirical guards approximate each color's own coordinate degrees.
This permits hypotheses only on the average of the three coordinates. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open scoped BigOperators
open WeightedKernel
universe u
variable {m : ℕ} {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

theorem mean_sampledSectionValue_relative_lower (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) (s : Fin 3) (j : Fin m) (c : V) :
    conditionalDegree P w s c - 3/(m : ℝ) ≤
      mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) := by
  rw [mean_sampledSectionValue P hw]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcast : (((m-1)*(m-2) : ℕ) : ℝ) = ((m : ℝ)-1)*(m-2) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hm]
    norm_num
  rw [hcast]
  have hD0 := conditionalDegree_nonneg P hw.1 s c
  have hD1 := conditionalDegree_le_one_of_probabilityWeight P hw s c
  have herr : (1-((m : ℝ)-1)*(m-2)/(m : ℝ)^2)*(m : ℝ) = 3-2/(m : ℝ) := by
    field_simp
    ring
  have hratio : 1-((m : ℝ)-1)*(m-2)/(m : ℝ)^2 ≤ 3/(m : ℝ) := by
    apply (le_div_iff₀ hmR).mpr
    rw [herr]
    exact sub_le_self _ (div_nonneg (by norm_num) hmR.le)
  have hratio1 : ((m : ℝ)-1)*(m-2)/(m : ℝ)^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hmR)).mpr
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [hm2]
  have hmul := mul_le_mul_of_nonneg_left hD1 (sub_nonneg.mpr hratio1)
  nlinarith only [hmul, hratio]

theorem fixed_empirical_degree_relative_bad_mass (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hcollision : 3/(m : ℝ) ≤ ξ/2) (s : Fin 3) (c : V) :
    mean (piWeight (fun _ : Fin m => w)) (fun σ =>
      if conditionalDegree P (empiricalWeight σ) s c ≤ conditionalDegree P w s c-ξ
      then 1 else 0) ≤ Real.exp (-(m : ℝ)*ξ^2/8) := by
  let j : Fin m := ⟨0, by omega⟩
  have hmean := mean_sampledSectionValue_relative_lower P hw hm s j c
  have htail := sampledSectionValue_lower_tail P hw s j c hξ
  unfold mean piWeight
  apply le_trans ?_ htail
  apply Finset.sum_le_sum
  intro σ _
  by_cases hbad : conditionalDegree P (empiricalWeight σ) s c ≤ conditionalDegree P w s c-ξ
  · have hb := (sampledSectionValue_le_empirical P σ s j c).trans hbad
    have ht : sampledSectionValue P s j c σ -
        mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) ≤ -(ξ/2) := by
      linarith only [hb,hmean,hcollision]
    simp only [hbad,ht,ite_true,mul_one,le_refl]
  · simp only [hbad,ite_false,mul_zero]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hw.1 (σ i)
    · exact le_rfl

theorem fixed_sampled_empirical_degree_relative_bad_mass (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hcollision : 3/(m : ℝ) ≤ ξ/2) (s : Fin 3) (j : Fin m) (c : V) :
    mean (fixedWeight w j c) (fun σ =>
      if conditionalDegree P (empiricalWeight σ) s (σ j) ≤ conditionalDegree P w s (σ j)-ξ
      then 1 else 0) ≤ Real.exp (-(m : ℝ)*ξ^2/8) := by
  have hmean := mean_sampledSectionValue_relative_lower P hw hm s j c
  have htail := sampledSectionValue_lower_tail P hw s j c hξ
  rw [mean, sum_fixedWeight_mul_update hw]
  simp only [Function.update_self,mul_ite,mul_one,mul_zero]
  apply le_trans ?_ htail
  apply Finset.sum_le_sum
  intro σ _
  by_cases hbad : conditionalDegree P (empiricalWeight (Function.update σ j c)) s c ≤
      conditionalDegree P w s c-ξ
  · have hb := (sampledSectionValue_le_empirical P (Function.update σ j c) s j c).trans hbad
    rw [sampledSectionValue_update_fixed] at hb
    have ht : sampledSectionValue P s j c σ -
        mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) ≤ -(ξ/2) := by
      linarith only [hb,hmean,hcollision]
    simp only [hbad,ht,ite_true,le_refl]
  · simp only [hbad,ite_false]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hw.1 (σ i)
    · exact le_rfl

theorem sampled_empirical_degree_relative_bad_mass (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hcollision : 3/(m : ℝ) ≤ ξ/2) (s : Fin 3) (j : Fin m) :
    mean (piWeight (fun _ : Fin m => w)) (fun σ =>
      if conditionalDegree P (empiricalWeight σ) s (σ j) ≤ conditionalDegree P w s (σ j)-ξ
      then 1 else 0) ≤ Real.exp (-(m : ℝ)*ξ^2/8) := by
  rw [← mean_fixedWeight_mixture w j]
  calc
    _ ≤ ∑ c, w c * Real.exp (-(m : ℝ)*ξ^2/8) := Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left
        (fixed_sampled_empirical_degree_relative_bad_mass P hw hm hξ hcollision s j c) (hw.1 c)
    _ = _ := by rw [← Finset.sum_mul,hw.2,one_mul]

theorem exists_relative_empirical_degree_guard (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hcollision : 3/(m : ℝ) ≤ ξ/2) (B : Finset V)
    (hfailure : 3*((B.card : ℝ)+m)*Real.exp (-(m : ℝ)*ξ^2/8) < 1) :
    ∃ σ : Fin m → V, (∀ j, 0 < w (σ j)) ∧
      ∀ (s : Fin 3) (x : B ⊕ Fin m),
        conditionalDegree P w s (Sum.elim Subtype.val σ x)-ξ <
          conditionalDegree P (empiricalWeight σ) s (Sum.elim Subtype.val σ x) := by
  classical
  let bad (a : Fin 3 × (B ⊕ Fin m)) (σ : Fin m → V) : ℝ :=
    if conditionalDegree P (empiricalWeight σ) a.1 (Sum.elim Subtype.val σ a.2) ≤
        conditionalDegree P w a.1 (Sum.elim Subtype.val σ a.2)-ξ then 1 else 0
  have hbad (a : Fin 3 × (B ⊕ Fin m)) :
      mean (piWeight (fun _ : Fin m => w)) (bad a) ≤ Real.exp (-(m : ℝ)*ξ^2/8) := by
    rcases a with ⟨s,x⟩
    cases x with
    | inl c => exact fixed_empirical_degree_relative_bad_mass P hw hm hξ hcollision s c
    | inr j => exact sampled_empirical_degree_relative_bad_mass P hw hm hξ hcollision s j
  have hexpect : mean (piWeight (fun _ : Fin m => w)) (fun σ => ∑ a, bad a σ) < 1 := by
    rw [mean_sum]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hbad a)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,nsmul_eq_mul] at hb
    exact hb.trans_lt hfailure
  obtain ⟨σ,hσ,hsum⟩ := exists_pos_weight_of_mean_lt
    (isProbabilityWeight_pi (fun _ : Fin m => hw)) hexpect
  refine ⟨σ,?_,?_⟩
  · intro j
    have hn := (Finset.prod_ne_zero_iff.mp (ne_of_gt hσ)) j (Finset.mem_univ j)
    exact lt_of_le_of_ne (hw.1 (σ j)) (Ne.symm hn)
  · intro s x
    by_contra! hb
    have hs := Finset.single_le_sum (s := Finset.univ) (f := fun a => bad a σ)
      (fun _ _ => by unfold bad; split_ifs <;> norm_num) (Finset.mem_univ (s,x))
    have he : bad (s,x) σ = 1 := by simp only [bad,hb,ite_true]
    rw [he] at hs
    exact (not_lt_of_ge hs) hsum

end SingletonTransfer.Palette
