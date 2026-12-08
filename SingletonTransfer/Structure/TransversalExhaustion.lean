module

public import SingletonTransfer.Structure.TransversalRestrictionDensity
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A genuine sequence of finite zero-class transversals -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Set Filter
open scoped ENNReal BigOperators Topology

universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J]

attribute [local instance] Classical.propDecidable

/-- Every countable class family has an increasing finite exhaustion whose retained-region
mass is positive from the first term onward. -/
theorem exists_positive_zeroClass_exhaustion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) :
    ∃ S : ℕ → Finset J, Monotone S ∧
      (∀ i, ∀ᶠ j in atTop, i ∈ S j) ∧
      (∀ j, 0 < μ.real (zeroClassTruncation A (S j))) ∧
      Tendsto (fun j => μ.real (zeroClassTruncation A (S j))) atTop (𝓝 1) := by
  let _ : Encodable J := Encodable.ofCountable J
  let C : ℕ → Finset J := fun j => (Finset.range j).preimage Encodable.encode
    Encodable.encode_injective.injOn
  have hCm : Monotone C := by
    intro a b hab i hi
    simp only [C, Finset.mem_preimage, Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi hab
  have hCc (i : J) : ∃ j, i ∈ C j :=
    ⟨Encodable.encode i + 1, by simp [C]⟩
  have ht := tendsto_zeroClassTruncation_mass μ A C hCm hCc
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (ht.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)))
  let S : ℕ → Finset J := fun j => C (j+j₀)
  have hSm : Monotone S := fun a b hab => hCm (Nat.add_le_add_right hab _)
  have hSc (i : J) : ∀ᶠ j in atTop, i ∈ S j := by
    obtain ⟨a, ha⟩ := hCc i
    exact eventually_atTop.mpr ⟨a, fun j hj => hCm (by omega : a ≤ j+j₀) ha⟩
  refine ⟨S, hSm, hSc, fun j => hj₀ (j+j₀) (by omega), ?_⟩
  exact tendsto_zeroClassTruncation_mass μ A S hSm (fun i => (hSc i).exists)

omit [Countable J] in
/-- Residual labels are present exactly when the residual region has positive measure. -/
def zeroClassResidualCount (μ : Measure Ω) (A : J → Set Ω) (j : ℕ) : ℕ :=
  if μ (zeroClassResidual A) = 0 then 0 else j+1

omit [Countable J] in
theorem zeroClassResidualCount_eq_zero_imp (μ : Measure Ω) (A : J → Set Ω) (j : ℕ) :
    zeroClassResidualCount μ A j = 0 → μ (zeroClassResidual A) = 0 := by
  unfold zeroClassResidualCount
  split_ifs with h
  · exact fun _ => h
  · simp

omit [Countable J] in
theorem zeroClassResidualCount_nonzero_imp (μ : Measure Ω) (A : J → Set Ω) (j : ℕ) :
    zeroClassResidualCount μ A j ≠ 0 → 0 < μ (zeroClassResidual A) := by
  intro h
  apply pos_iff_ne_zero.mpr
  intro he
  exact h (by simp [zeroClassResidualCount, he])

omit [Countable J] in
def zeroClassResidualWeight (μ : Measure Ω) (A : J → Set Ω) (S : ℕ → Finset J) (j : ℕ) : ℝ :=
  μ.real (zeroClassResidual A) /
    ((zeroClassResidualCount μ A j : ℝ) * μ.real (zeroClassTruncation A (S j)))

omit [Countable J] in
theorem zeroClassResidualWeight_nonneg (μ : Measure Ω) (A : J → Set Ω) (S : ℕ → Finset J) (j : ℕ) :
    0 ≤ zeroClassResidualWeight μ A S j := div_nonneg measureReal_nonneg (by positivity)

omit [Countable J] in
/-- Splitting a fixed residual mass among an increasing number of labels sends every
residual label weight to zero. -/
theorem tendsto_zeroClassResidualWeight (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (S : ℕ → Finset J)
    (hmass : Tendsto (fun j => μ.real (zeroClassTruncation A (S j))) atTop (𝓝 1)) :
    Tendsto (zeroClassResidualWeight μ A S) atTop (𝓝 0) := by
  change Tendsto (fun j => μ.real (zeroClassResidual A) /
    ((zeroClassResidualCount μ A j : ℝ) * μ.real (zeroClassTruncation A (S j)))) atTop (𝓝 0)
  by_cases hR : μ (zeroClassResidual A) = 0
  · simpa only [measureReal_def, hR, ENNReal.toReal_zero, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)))
  · have ht := (tendsto_const_div_atTop_nhds_zero_nat (μ.real (zeroClassResidual A))).comp
      (tendsto_add_atTop_nat 1)
    have hd := ht.div hmass (by norm_num : (1 : ℝ) ≠ 0)
    change Tendsto (fun j : ℕ => μ.real (zeroClassResidual A) / ((j+1 : ℕ) : ℝ) /
      μ.real (zeroClassTruncation A (S j))) atTop (𝓝 (0 / (1 : ℝ))) at hd
    simpa only [zeroClassResidualCount, ite_eq_right hR, div_div, zero_div] using hd

/-- The exact mixtures of the actual conditional sampling laws converge in edge density
to the original hypergraphon, with no density-convergence premise on the samples. -/
theorem tendsto_zeroClass_mixture_edgeDensity {k : ℕ} (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (S : ℕ → Finset J) (hS : ∀ j, 0 < μ.real (zeroClassTruncation A (S j)))
    (hmass : Tendsto (fun j => μ.real (zeroClassTruncation A (S j))) atTop (𝓝 1)) :
    Tendsto (fun j => W.edgeDensity
      (mixtureMeasure (zeroClassSampleWeight μ A (S j) (zeroClassResidualCount μ A j))
        (zeroClassSampleLaw μ A (S j) (zeroClassResidualCount μ A j))))
      atTop (𝓝 (W.edgeDensity μ)) := by
  have he (j : ℕ) := mixtureMeasure_zeroClassSample μ A hA hdisj (S j)
    (zeroClassResidualCount μ A j) (hS j) (zeroClassResidualCount_eq_zero_imp μ A j)
  simp_rw [he]
  exact W.tendsto_edgeDensity_cond_of_mass μ (fun j => zeroClassTruncation A (S j))
    (fun j => measurableSet_zeroClassTruncation A hA (S j)) hmass

end SingletonTransfer.Structure.Hypergraphon
