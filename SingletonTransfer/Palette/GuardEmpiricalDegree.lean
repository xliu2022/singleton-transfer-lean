module

public import SingletonTransfer.Palette.RainbowDegreeConcentration
public import SingletonTransfer.Palette.EmpiricalWeights
public import SingletonTransfer.Palette.NormalizedCoordinateRestriction

/-!
# Empirical degree guards retaining prescribed colors

A fixed prescribed color has the same lower-tail bound as a conditioned
sample position. A union over the prescribed colors and the actual sample
positions therefore retains every required color, independently of the
ambient palette size.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {m : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem conditionalDegree_empirical_eq (P : Palette 3 V) (σ : Fin m → V)
    (s : Fin 3) (c : V) : conditionalDegree P (empiricalWeight σ) s c =
      (∑ a : Fin m, ∑ b : Fin m,
        if Fin.insertNth s c ![σ a, σ b] ∈ P.tuples then (1 : ℝ) else 0) / (m : ℝ) ^ 2 := by
  classical
  rw [conditionalDegree_eq_mean_section, empiricalWeight_eq_pushWeight]
  unfold mean piWeight
  rw [sum_prod_pushWeight_mul]
  rw [← (finTwoArrowEquiv (Fin m)).symm.sum_comp]
  simp only [finTwoArrowEquiv_symm_apply, Fintype.sum_prod_type, Fin.prod_univ_two,
    uniformFinWeight]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  have he : σ ∘ ![a, b] = ![σ a, σ b] := by funext i; fin_cases i <;> rfl
  rw [he]
  split_ifs <;> ring

theorem sampledSectionValue_le_empirical (P : Palette 3 V) (σ : Fin m → V)
    (s : Fin 3) (j : Fin m) (c : V) :
    sampledSectionValue P s j c σ ≤ conditionalDegree P (empiricalWeight σ) s c := by
  rw [conditionalDegree_empirical_eq]
  unfold sampledSectionValue
  apply div_le_div_of_nonneg_right _ (sq_nonneg (m : ℝ))
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin m × Fin m =>
      if Fin.insertNth s c ![σ p.1, σ p.2] ∈ P.tuples then (1 : ℝ) else 0)
      (Finset.subset_univ (otherPositionPairs j)) (fun _ _ _ => by split_ifs <;> norm_num))

theorem fixed_empirical_degree_bad_mass (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {d ξ : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) (hξ : 0 ≤ ξ)
    (hcollision : 3 / (m : ℝ) ≤ ξ / 2) (s : Fin 3) {c : V} (hc : 0 < w c) :
    mean (piWeight (fun _ : Fin m => w)) (fun σ =>
      if conditionalDegree P (empiricalWeight σ) s c ≤ d - ξ then 1 else 0) ≤
        Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
  classical
  let j : Fin m := ⟨0, by omega⟩
  have hmean := mean_sampledSectionValue_lower P hw hm hd s j hc
  have htail := sampledSectionValue_lower_tail P hw s j c hξ
  unfold mean piWeight
  apply le_trans ?_ htail
  apply Finset.sum_le_sum
  intro σ _
  by_cases hbad : conditionalDegree P (empiricalWeight σ) s c ≤ d - ξ
  · have hb := (sampledSectionValue_le_empirical P σ s j c).trans hbad
    have ht : sampledSectionValue P s j c σ -
        mean (piWeight (fun _ : Fin m => w)) (sampledSectionValue P s j c) ≤ -(ξ / 2) := by
      linarith only [hb, hmean, hcollision]
    simp only [hbad, ht, ite_true, mul_one, le_refl]
  · simp only [hbad, ite_false, mul_zero]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hw.1 (σ i)
    · exact le_rfl

theorem sampled_empirical_degree_bad_mass (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {d ξ : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) (hξ : 0 ≤ ξ)
    (hcollision : 3 / (m : ℝ) ≤ ξ / 2) (s : Fin 3) (j : Fin m) :
    mean (piWeight (fun _ : Fin m => w)) (fun σ =>
      if conditionalDegree P (empiricalWeight σ) s (σ j) ≤ d - ξ then 1 else 0) ≤
        Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
  classical
  have htail := sampledRainbow_degree_bad_mass P hw hm hd hξ hcollision s j
  unfold mean piWeight
  apply le_trans ?_ htail
  apply Finset.sum_le_sum
  intro σ _
  have hmono : conditionalDegree (sampledRainbow P σ) (uniformFinWeight m) s j ≤
      conditionalDegree P (empiricalWeight σ) s (σ j) := by
    rw [empiricalWeight_eq_pushWeight]
    exact (sampledRainbowHom P σ).conditionalDegree_le
      (isProbabilityWeight_uniformFinWeight (by omega)) s j
  by_cases hbad : conditionalDegree P (empiricalWeight σ) s (σ j) ≤ d - ξ
  · have ht := hmono.trans hbad
    simp only [hbad, ht, ite_true, mul_one, le_refl]
  · simp only [hbad, ite_false, mul_zero]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hw.1 (σ i)
    · exact le_rfl

theorem exists_empirical_degree_guard (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hm : 2 ≤ m) {d ξ : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) (hξ : 0 ≤ ξ)
    (hcollision : 3 / (m : ℝ) ≤ ξ / 2) (B : Finset V)
    (hB : ∀ c ∈ B, 0 < w c)
    (hfailure : 3 * ((B.card : ℝ) + m) * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) < 1) :
    ∃ σ : Fin m → V, (∀ j, 0 < w (σ j)) ∧
      ∀ (s : Fin 3) (x : B ⊕ Fin m),
        d - ξ < conditionalDegree P (empiricalWeight σ) s (Sum.elim Subtype.val σ x) := by
  classical
  let bad (a : Fin 3 × (B ⊕ Fin m)) (σ : Fin m → V) : ℝ :=
    if conditionalDegree P (empiricalWeight σ) a.1 (Sum.elim Subtype.val σ a.2) ≤ d - ξ then 1 else 0
  have hbad (a : Fin 3 × (B ⊕ Fin m)) :
      mean (piWeight (fun _ : Fin m => w)) (bad a) ≤ Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
    rcases a with ⟨s, x⟩
    cases x with
    | inl c => exact fixed_empirical_degree_bad_mass P hw hm hd hξ hcollision s (hB c.val c.property)
    | inr j => exact sampled_empirical_degree_bad_mass P hw hm hd hξ hcollision s j
  have hexpect : mean (piWeight (fun _ : Fin m => w)) (fun σ => ∑ a, bad a σ) < 1 := by
    rw [mean_sum]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hbad a)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, nsmul_eq_mul] at hb
    exact hb.trans_lt hfailure
  obtain ⟨σ, hσ, hsum⟩ := exists_pos_weight_of_mean_lt
    (isProbabilityWeight_pi (fun _ : Fin m => hw)) hexpect
  refine ⟨σ, ?_, ?_⟩
  · intro j
    have hn := (Finset.prod_ne_zero_iff.mp (ne_of_gt hσ)) j (Finset.mem_univ j)
    exact lt_of_le_of_ne (hw.1 (σ j)) (Ne.symm hn)
  · intro s x
    by_contra! hb
    have hs := Finset.single_le_sum (s := Finset.univ) (f := fun a => bad a σ)
      (fun _ _ => by unfold bad; split_ifs <;> norm_num) (Finset.mem_univ (s, x))
    have he : bad (s, x) σ = 1 := by simp only [bad, hb, ite_true]
    rw [he] at hs
    exact (not_lt_of_ge hs) hsum

end SingletonTransfer.Palette
