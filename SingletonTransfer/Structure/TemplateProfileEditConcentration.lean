module

public import SingletonTransfer.Structure.TemplateProfileEditLaw
public import SingletonTransfer.Weighted.BlockVariance
public import SingletonTransfer.Weighted.IndependentMoments

/-!
# Concentration of actual template class frequencies

The class counts come from the independent class labels used in `sampleLaw`.
Their exact second moments imply vanishing expected edit distance from the
canonical rounded realization.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

variable {k n : ℕ}

theorem empiricalWeight_sub_eq_coordinateSum (T : FiniteWeightedTemplate k)
    (hn : 0 < n) (i : Fin T.classCount) (label : Fin n → Fin T.classCount) :
    pushWeight label (uniformFinWeight n) i - T.weight i =
      (1 / (n : ℝ)) * coordinateSum
        (fun _ : Fin n => centeredIndicator T.weight {i}) label := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcount : (∑ v : Fin n, indicator {i} (label v)) = (labelFiber label i).card := by
    simp only [indicator, Finset.mem_singleton]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, labelFiber]
  rw [T.pushWeight_eq_labelFiber_div]
  simp only [coordinateSum, centeredIndicator, mass, Finset.sum_singleton,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hcount]
  field_simp

/-- The exact Bernoulli variance divided by the number of actual iid labels. -/
theorem mean_sq_empiricalWeight_sub (T : FiniteWeightedTemplate k)
    (hn : 0 < n) (i : Fin T.classCount) :
    mean (piWeight (fun _ : Fin n => T.weight))
      (fun label => (pushWeight label (uniformFinWeight n) i - T.weight i)^2) =
      T.weight i * (1 - T.weight i) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [T.empiricalWeight_sub_eq_coordinateSum hn i, mul_pow]
  rw [mean_const_mul]
  change (1 / (n : ℝ))^2 * normSq (piWeight (fun _ : Fin n => T.weight))
    (coordinateSum (fun _ : Fin n => centeredIndicator T.weight {i})) = _
  rw [normSq_coordinateSum_eq (fun _ : Fin n => T.probability)
    (fun _ => mean_centeredIndicator T.probability {i})]
  simp only [normSq_centeredIndicator T.probability, mass, Finset.sum_singleton,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem mean_abs_empiricalWeight_sub_le (T : FiniteWeightedTemplate k)
    (hn : 0 < n) (i : Fin T.classCount) :
    mean (piWeight (fun _ : Fin n => T.weight))
      (fun label => |pushWeight label (uniformFinWeight n) i - T.weight i|) ≤
      Real.sqrt (1 / (n : ℝ)) := by
  have h := mean_abs_le_sqrt_mean_sq
    (isProbabilityWeight_pi (fun _ : Fin n => T.probability))
    (fun label => pushWeight label (uniformFinWeight n) i - T.weight i)
  rw [T.mean_sq_empiricalWeight_sub hn i] at h
  apply h.trans (Real.sqrt_le_sqrt ?_)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have h0 := (T.positive i).le
  have h1 := T.probability.le_one i
  nlinarith only [h0, h1, sq_nonneg (T.weight i)]

theorem tendsto_mean_abs_empiricalWeight_sub (T : FiniteWeightedTemplate k)
    (i : Fin T.classCount) :
    Tendsto (fun n : ℕ => mean (piWeight (fun _ : Fin n => T.weight))
      (fun label => |pushWeight label (uniformFinWeight n) i - T.weight i|))
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    mean_nonneg (isProbabilityWeight_pi (fun _ => T.probability)).1
      (fun _ => abs_nonneg _))
    ((eventually_ge_atTop 1).mono fun n hn => T.mean_abs_empiricalWeight_sub_le (by omega) i)
  simpa only [Real.sqrt_zero] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).sqrt

/-- The actual iid template sample has expected edit distance tending to
zero from its canonical rounded realization. -/
theorem tendsto_mean_editDistance_sample_realization (T : FiniteWeightedTemplate k)
    (hk : 0 < k) :
    Tendsto (fun n : ℕ => mean (T.sampleLaw n)
      (fun G => editDistance G (T.realization n))) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, 0 < n →
      mean (T.sampleLaw n) (fun G => editDistance G (T.realization n)) ≤
        (k : ℝ) * ∑ i, (mean (piWeight (fun _ : Fin n => T.weight))
          (fun label => |pushWeight label (uniformFinWeight n) i - T.weight i|) +
            |T.weight i - pushWeight (T.canonicalLabel n) (uniformFinWeight n) i|) := by
    intro n hn
    rw [sampleLaw, mean_pushWeight]
    change mean (piWeight (fun _ : Fin n => T.weight))
      (fun label => editDistance (T.realize label) (T.realize (T.canonicalLabel n))) ≤ _
    calc
      _ ≤ mean (piWeight (fun _ : Fin n => T.weight))
          (fun label => (k : ℝ) * ∑ i,
            (|pushWeight label (uniformFinWeight n) i - T.weight i| +
              |T.weight i - pushWeight (T.canonicalLabel n) (uniformFinWeight n) i|)) := by
        apply mean_mono (isProbabilityWeight_pi (fun _ : Fin n => T.probability)).1
        intro label
        apply (T.editDistance_realize_le_proportions hk label (T.canonicalLabel n) hn).trans
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        apply Finset.sum_le_sum
        intro i _
        exact abs_sub_le _ _ _
      _ = _ := by
        rw [mean_const_mul, mean_sum]
        apply congrArg ((k : ℝ) * ·)
        apply Finset.sum_congr rfl
        intro i _
        rw [mean_add, mean_const (isProbabilityWeight_pi (fun _ : Fin n => T.probability))]
  have hlim : Tendsto (fun n : ℕ => (k : ℝ) * ∑ i,
      (mean (piWeight (fun _ : Fin n => T.weight))
        (fun label => |pushWeight label (uniformFinWeight n) i - T.weight i|) +
          |T.weight i - pushWeight (T.canonicalLabel n) (uniformFinWeight n) i|))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ =>
      (T.tendsto_mean_abs_empiricalWeight_sub i).add
        (((T.tendsto_canonicalLabel_proportions i).const_sub (T.weight i)).abs))
    simpa only [sub_self, abs_zero, zero_add, Finset.sum_const_zero, mul_zero] using
      h.const_mul (k : ℝ)
  exact squeeze_zero' (Eventually.of_forall fun n =>
    mean_nonneg (T.sampleLaw_probability n).1 (fun G => editDistance_nonneg G (T.realization n)))
    ((eventually_ge_atTop 1).mono fun n hn => hbound n (by omega)) hlim

end SingletonTransfer.Structure.FiniteWeightedTemplate
