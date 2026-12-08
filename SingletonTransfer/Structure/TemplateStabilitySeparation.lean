module

public import SingletonTransfer.Structure.TemplateExtremalProfiles
public import SingletonTransfer.Structure.TemplateStabilityNumberReverse

/-!
# Genuine finite separation lower bounds for stability numbers

Different homomorphism limits cannot be approximated by the same comparison
graph with vanishing edit error. A finite family of actual near-extremal
sequences at common orders therefore requires at least as many comparisons.
The comparisons may be arbitrary finite graphs.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology

attribute [local instance] Classical.propDecidable

universe u v
variable {k s t : ℕ} {ι : Type u} {C : ι → Type v}

/-- Any stable comparison list must have at least one entry for each of
finitely many distinct limits of genuine near-extremal sequences at the
same orders. -/
theorem StableWith.card_le_of_distinct_profile_limits
    {F : ∀ i, KGraph k (C i)} (hstable : StableWith F t)
    (p : Fin s → HomProfile k) (hinj : Function.Injective p)
    {N : ℕ → ℕ} (G : ∀ _a : Fin s, ∀ j, KGraph k (Fin (N j)))
    (hG : ∀ a, NearExtremal F N (G a))
    (hlim : ∀ a A, Tendsto (fun j => finiteHomDensity A (G a j)) atTop (𝓝 (p a A : ℝ))) :
    s ≤ t := by
  obtain ⟨ht, L, hL⟩ := hstable
  choose selected hselected using fun a j => exists_comparisonDistance_eq
    (L (N j)) (G a j) ht
  have herror (a : Fin s) : Tendsto
      (fun j => editDistance (G a j) (L (N j) (selected a j))) atTop (𝓝 0) :=
    (hL N (G a) (hG a)).congr (hselected a)
  have hdistinct (a b : Fin s) (hab : a ≠ b) :
      ∀ᶠ j in atTop, selected a j ≠ selected b j := by
    by_contra hnot
    have hfreq : ∃ᶠ j in atTop, selected a j = selected b j := by
      simpa only [not_not] using Filter.not_eventually.mp hnot
    obtain ⟨φ, hφ, hsame⟩ := extraction_of_frequently_atTop hfreq
    have hsmall : Tendsto (fun j => editDistance (G a (φ j)) (G b (φ j))) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => editDistance_nonneg _ _) ?_
        (by simpa only [zero_add] using
          ((herror a).comp hφ.tendsto_atTop).add ((herror b).comp hφ.tendsto_atTop))
      intro j
      have h := editDistance_triangle (G a (φ j))
        (L (N (φ j)) (selected a (φ j))) (G b (φ j))
      rw [editDistance_comm (L (N (φ j)) (selected a (φ j))) (G b (φ j)), hsame j] at h
      simpa only [Function.comp_apply, hsame j] using h
    have he : p a = p b := by
      funext A
      apply Subtype.ext
      have h := tendsto_finiteHomDensity_of_editDistance A (N ∘ φ)
        (fun j => G a (φ j)) (fun j => G b (φ j))
        ((hG a).1.comp hφ.tendsto_atTop) hsmall ((hlim a A).comp hφ.tendsto_atTop)
      exact tendsto_nhds_unique h ((hlim b A).comp hφ.tendsto_atTop)
    exact hab (hinj he)
  have hall (a b : Fin s) : ∀ᶠ j in atTop,
      a ≠ b → selected a j ≠ selected b j := by
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => (h hab).elim
    · exact (hdistinct a b hab).mono (fun _ h _ => h)
  obtain ⟨j, hj⟩ := ((Filter.eventually_all).mpr
    (fun a => (Filter.eventually_all).mpr (hall a))).exists
  have hsel : Function.Injective (fun a => selected a j) := by
    intro a b he
    by_contra hab
    exact hj a b hab he
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hsel

/-- The same finite separation statement for the least comparison number,
including the case where no finite list is stable. -/
theorem le_stabilityNumber_of_distinct_profile_limits
    (F : ∀ i, KGraph k (C i))
    (p : Fin s → HomProfile k) (hinj : Function.Injective p)
    {N : ℕ → ℕ} (G : ∀ _a : Fin s, ∀ j, KGraph k (Fin (N j)))
    (hG : ∀ a, NearExtremal F N (G a))
    (hlim : ∀ a A, Tendsto (fun j => finiteHomDensity A (G a j)) atTop (𝓝 (p a A : ℝ))) :
    (s : ℕ∞) ≤ stabilityNumber F := by
  by_cases hex : ∃ t, StableWith F t
  · have h := StableWith.card_le_of_distinct_profile_limits (Nat.find_spec hex) p hinj G hG hlim
    simp only [stabilityNumber, dite_eq_left hex]
    exact_mod_cast h
  · rw [(stabilityNumber_eq_top_iff F).mpr hex]
    exact le_top

/-- A stable list of distinct template profiles is minimal whenever the
canonical realizations themselves form genuine near-extremal sequences.
This is a general finite separation lemma, with no external seed theorem. -/
theorem stabilityNumber_eq_of_distinct_template_list
    (F : ∀ i, KGraph k (C i)) (T : Fin s → FiniteWeightedTemplate k)
    (hstable : StableRelativeTo F T)
    (hinj : Function.Injective (fun a => (T a).profile))
    (hT : ∀ a, NearExtremal F id (T a).realization) : stabilityNumber F = (s : ℕ∞) := by
  apply le_antisymm (stabilityNumber_le_of_stableWith hstable.stableWith)
  exact le_stabilityNumber_of_distinct_profile_limits F (fun a => (T a).profile) hinj
    (fun a n => (T a).realization n) hT
    (fun a A => (T a).tendsto_finiteHomDensity_realization A)

end SingletonTransfer.Structure
