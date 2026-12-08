module

public import SingletonTransfer.Structure.ZeroClassSampling
public import SingletonTransfer.Structure.SamplingMixture
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # The transversal mixture is the normalized restriction to the retained classes -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Filter
open scoped ENNReal BigOperators Topology

universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J]

attribute [local instance] Classical.propDecidable

def zeroClassTruncation (A : J → Set Ω) (S : Finset J) : Set Ω :=
  zeroClassResidual A ∪ ⋃ i : S, A i.val

theorem measurableSet_zeroClassTruncation (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (S : Finset J) : MeasurableSet (zeroClassTruncation A S) :=
  (measurableSet_zeroClassResidual A hA).union (MeasurableSet.iUnion (fun i => hA i.val))

omit [Countable J] [MeasurableSpace Ω] in
theorem zeroClassResidual_disjoint_truncation (A : J → Set Ω) (S : Finset J) :
    Disjoint (zeroClassResidual A) (⋃ i : S, A i.val) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact hx (mem_iUnion.mpr ⟨i.val, hi⟩)

/-- The retained mass is the residual mass plus the masses of the retained classes. -/
theorem zeroClassTruncation_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) (S : Finset J) :
    μ.real (zeroClassTruncation A S) = μ.real (zeroClassResidual A) + ∑ i : S, μ.real (A i.val) := by
  rw [zeroClassTruncation, measureReal_union (zeroClassResidual_disjoint_truncation A S)
    (MeasurableSet.iUnion (fun i => hA i.val)), measureReal_iUnion_fintype]
  · intro i j hij
    exact hdisj (fun h => hij (Subtype.ext h))
  · exact fun i => hA i.val

omit [Countable J] in
def zeroClassSampleWeight (μ : Measure Ω) (A : J → Set Ω) (S : Finset J) (N : ℕ) :
    S ⊕ Fin N → ℝ :=
  Sum.elim (fun i => μ.real (A i.val) / μ.real (zeroClassTruncation A S))
    (fun _ => μ.real (zeroClassResidual A) / ((N : ℝ) * μ.real (zeroClassTruncation A S)))

theorem zeroClassSampleWeight_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) (S : Finset J) (N : ℕ)
    (hS : 0 < μ.real (zeroClassTruncation A S))
    (hR : N = 0 → μ (zeroClassResidual A) = 0) :
    Palette.IsProbabilityWeight (zeroClassSampleWeight μ A S N) := by
  constructor
  · intro v
    cases v <;> exact div_nonneg measureReal_nonneg (by positivity)
  · have hmass := zeroClassTruncation_mass μ A hA hdisj S
    simp only [zeroClassSampleWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hN : N = 0
    · have hr : μ.real (zeroClassResidual A) = 0 := by simp [measureReal_def, hR hN]
      simp only [hN, Nat.cast_zero, zero_mul, div_zero, add_zero]
      rw [hr, zero_add] at hmass
      rw [← hmass, div_self (ne_of_gt hS)]
    · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      field_simp
      nlinarith only [hmass]

private theorem measure_smul_cond_eq_restrict (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) : μ A • μ[|A] = μ.restrict A := by
  ext E hE
  rw [Measure.smul_apply, smul_eq_mul, mul_comm, cond_mul_eq_inter hA E μ,
    Measure.restrict_apply hE, inter_comm]

private theorem normalized_smul_cond (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (μ.real A / b) • μ[|A] = (ENNReal.ofReal b)⁻¹ • μ.restrict A := by
  rw [ENNReal.ofReal_div_of_pos hb, ofReal_measureReal, div_eq_mul_inv, mul_comm,
    mul_smul, measure_smul_cond_eq_restrict μ A hA]

/-- Splitting the residual weight among finitely many labels does not change its mixture law. -/
private theorem residual_sum_smul_cond (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Set Ω) (hR : MeasurableSet R) (N : ℕ) {b : ℝ} (hb : 0 < b)
    (hzero : N = 0 → μ R = 0) :
    (∑ _j : Fin N, ENNReal.ofReal (μ.real R / ((N : ℝ) * b)) • μ[|R]) =
      (ENNReal.ofReal b)⁻¹ • μ.restrict R := by
  by_cases hN : N = 0
  · have hr : μ.restrict R = 0 := Measure.restrict_eq_zero.mpr (hzero hN)
    simp [hN, hr]
  · have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsum : (∑ _j : Fin N, ENNReal.ofReal (μ.real R / ((N : ℝ) * b))) =
        ENNReal.ofReal (μ.real R / b) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg measureReal_nonneg (by positivity))]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← Finset.sum_smul, hsum, normalized_smul_cond μ R hR hb]

/-- The actual finite weighted collection of conditional laws is precisely the normalized
restriction to the residual region and the retained zero classes. -/
theorem mixtureMeasure_zeroClassSample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) (S : Finset J) (N : ℕ)
    (hS : 0 < μ.real (zeroClassTruncation A S))
    (hR : N = 0 → μ (zeroClassResidual A) = 0) :
    mixtureMeasure (zeroClassSampleWeight μ A S N) (zeroClassSampleLaw μ A S N) =
      μ[|zeroClassTruncation A S] := by
  have hU : MeasurableSet (⋃ i : S, A i.val) := MeasurableSet.iUnion (fun i => hA i.val)
  have hd : Pairwise (fun i j : S => Disjoint (A i.val) (A j.val)) :=
    fun i j hij => hdisj (fun h => hij (Subtype.ext h))
  unfold mixtureMeasure zeroClassSampleWeight zeroClassSampleLaw
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [normalized_smul_cond μ _ (hA _) hS]
  rw [residual_sum_smul_cond μ (zeroClassResidual A) (measurableSet_zeroClassResidual A hA) N hS hR,
    ← Finset.smul_sum, ← smul_add, add_comm]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hd (fun i => hA i.val),
    ← Measure.restrict_union (zeroClassResidual_disjoint_truncation A S) hU]
  rw [ofReal_measureReal]
  rfl

omit [Countable J] [MeasurableSpace Ω] in
theorem zeroClassTruncation_mono (A : J → Set Ω) {S T : Finset J} (hST : S ⊆ T) :
    zeroClassTruncation A S ⊆ zeroClassTruncation A T := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨i.val, hST i.property⟩, hi⟩)

omit [Countable J] [MeasurableSpace Ω] in
theorem iUnion_zeroClassTruncation_eq_univ (A : J → Set Ω) (S : ℕ → Finset J)
    (hcover : ∀ i, ∃ n, i ∈ S n) : (⋃ n, zeroClassTruncation A (S n)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ ⋃ i, A i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := hcover i
    exact mem_iUnion.mpr ⟨n, Or.inr (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)⟩
  · exact mem_iUnion.mpr ⟨0, Or.inl hx⟩

omit [Countable J] in
/-- Increasing finite collections exhaust all class mass together with the residual region. -/
theorem tendsto_zeroClassTruncation_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (S : ℕ → Finset J) (hS : Monotone S)
    (hcover : ∀ i, ∃ n, i ∈ S n) :
    Tendsto (fun n => μ.real (zeroClassTruncation A (S n))) atTop (𝓝 1) := by
  have ht := tendsto_measure_iUnion_atTop (μ := μ)
    (fun a b hab => zeroClassTruncation_mono A (hS hab))
  rw [iUnion_zeroClassTruncation_eq_univ A S hcover, measure_univ] at ht
  simpa only [measureReal_def, ENNReal.toReal_one, Function.comp_def] using
    (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht

end SingletonTransfer.Structure.Hypergraphon
