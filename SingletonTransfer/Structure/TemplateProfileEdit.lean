module

public import SingletonTransfer.Structure.TemplateProfileEditConcentration

/-!
# Equality of finite-template profiles is exactly asymptotic edit equivalence

Equal homomorphism profiles give identical actual iid finite-sample laws.
Both templates' canonical realizations approach that same law in expected
edit distance, so the triangle inequality proves the required edit limit.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-- Finite templates with identical weighted homomorphism profiles have
canonical realizations at vanishing normalized edit distance. -/
theorem tendsto_editDistance_realization_of_profile_eq
    (P Q : FiniteWeightedTemplate k) (hk : 0 < k) (hprofile : P.profile = Q.profile) :
    Tendsto (fun n : ℕ => editDistance (P.realization n) (Q.realization n))
      atTop (𝓝 0) := by
  have hbound (n : ℕ) : editDistance (P.realization n) (Q.realization n) ≤
      mean (P.sampleLaw n) (fun G => editDistance G (P.realization n)) +
        mean (Q.sampleLaw n) (fun G => editDistance G (Q.realization n)) := by
    calc
      _ = mean (P.sampleLaw n)
          (fun _ => editDistance (P.realization n) (Q.realization n)) :=
        (mean_const (P.sampleLaw_probability n) _).symm
      _ ≤ mean (P.sampleLaw n) (fun G =>
          editDistance G (P.realization n) + editDistance G (Q.realization n)) := by
        apply mean_mono (P.sampleLaw_probability n).1
        intro G
        simpa only [editDistance_comm (P.realization n) G] using
          editDistance_triangle (P.realization n) G (Q.realization n)
      _ = _ := by
        rw [mean_add]
        exact congrArg (mean (P.sampleLaw n) (fun G => editDistance G (P.realization n)) + ·)
          (congrArg (fun law => mean law (fun G => editDistance G (Q.realization n)))
            (P.sampleLaw_eq_of_profile_eq Q hprofile n))
  have hlim := (P.tendsto_mean_editDistance_sample_realization hk).add
    (Q.tendsto_mean_editDistance_sample_realization hk)
  simp only [zero_add] at hlim
  exact squeeze_zero (fun _ => editDistance_nonneg _ _) hbound hlim

/-- The same conclusion holds along any prescribed sequence of diverging orders. -/
theorem tendsto_editDistance_realization_of_profile_eq_of_tendsto
    (P Q : FiniteWeightedTemplate k) (hk : 0 < k) (hprofile : P.profile = Q.profile)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => editDistance (P.realization (N j)) (Q.realization (N j)))
      atTop (𝓝 0) :=
  (P.tendsto_editDistance_realization_of_profile_eq Q hk hprofile).comp hN

/-- Vanishing edit distance also forces equality of every weighted template
homomorphism density, by the genuine realization limits. -/
theorem profile_eq_of_tendsto_editDistance_realization
    (P Q : FiniteWeightedTemplate k)
    (hd : Tendsto (fun n : ℕ => editDistance (P.realization n) (Q.realization n))
      atTop (𝓝 0)) : P.profile = Q.profile := by
  funext A
  apply Subtype.ext
  have h := tendsto_finiteHomDensity_of_editDistance A (fun n => n)
    P.realization Q.realization tendsto_id hd (P.tendsto_finiteHomDensity_realization A)
  exact tendsto_nhds_unique h (Q.tendsto_finiteHomDensity_realization A)

/-- For finite templates, homomorphism equivalence and asymptotic edit
equivalence of their canonical realizations coincide. -/
theorem profile_eq_iff_tendsto_editDistance_realization
    (P Q : FiniteWeightedTemplate k) (hk : 0 < k) :
    P.profile = Q.profile ↔
      Tendsto (fun n : ℕ => editDistance (P.realization n) (Q.realization n))
        atTop (𝓝 0) :=
  ⟨P.tendsto_editDistance_realization_of_profile_eq Q hk,
    P.profile_eq_of_tendsto_editDistance_realization Q⟩

end SingletonTransfer.Structure.FiniteWeightedTemplate
