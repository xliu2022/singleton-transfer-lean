module

public import SingletonTransfer.Structure.TemplateEdit
public import SingletonTransfer.Structure.TemplateJoin
public import SingletonTransfer.Structure.Stability

/-! Definition 5.1 with actual finite realizations and independence of rounding. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology BigOperators

variable {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem comparisonDistance_change_comparisons_le
    (T U : Fin t → KGraph k V) (G : KGraph k V) (ht : 0 < t) :
    comparisonDistance U G ≤ comparisonDistance T G + ∑ i, editDistance (T i) (U i) := by
  obtain ⟨i, hi⟩ := exists_comparisonDistance_eq T G ht
  calc
    _ ≤ editDistance G (U i) := comparisonDistance_le U G i
    _ ≤ editDistance G (T i) + editDistance (T i) (U i) := editDistance_triangle _ _ _
    _ ≤ _ := by
      rw [hi]
      exact add_le_add le_rfl (Finset.single_le_sum (fun i _ => editDistance_nonneg (T i) (U i))
        (Finset.mem_univ i))

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology BigOperators

attribute [local instance] Classical.propDecidable

universe u v
variable {k t : ℕ} {ι : Type u} {C : ι → Type v}

/-- Stability relative to a fixed list of weighted templates, using their
canonical integer realizations at the order of each graph being compared. -/
def StableRelativeTo (F : ∀ i, KGraph k (C i)) (T : Fin t → FiniteWeightedTemplate k) : Prop :=
  0 < t ∧ ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))),
    NearExtremal F n G →
      Tendsto (fun j => comparisonDistance (fun i => (T i).realization (n j)) (G j))
        atTop (nhds 0)

def fixedTemplateStabilityNumber (F : ∀ i, KGraph k (C i)) : ℕ∞ :=
  if h : ∃ t, ∃ T : Fin t → FiniteWeightedTemplate k, StableRelativeTo F T then
    (Nat.find h : ℕ∞) else ⊤

theorem StableRelativeTo.stableWith {F : ∀ i, KGraph k (C i)}
    {T : Fin t → FiniteWeightedTemplate k} (h : StableRelativeTo F T) : StableWith F t :=
  ⟨h.1, fun n i => (T i).realization n, h.2⟩

theorem fixedTemplateStabilityNumber_eq_top_iff (F : ∀ i, KGraph k (C i)) :
    fixedTemplateStabilityNumber F = ⊤ ↔
      ¬ ∃ t, ∃ T : Fin t → FiniteWeightedTemplate k, StableRelativeTo F T := by
  unfold fixedTemplateStabilityNumber
  split <;> simp_all

theorem stabilityNumber_le_fixedTemplateStabilityNumber (F : ∀ i, KGraph k (C i)) :
    stabilityNumber F ≤ fixedTemplateStabilityNumber F := by
  by_cases h : ∃ t, ∃ T : Fin t → FiniteWeightedTemplate k, StableRelativeTo F T
  · obtain ⟨T, hT⟩ := Nat.find_spec h
    have hle := stabilityNumber_le_of_stableWith hT.stableWith
    simpa only [fixedTemplateStabilityNumber, dite_eq_left h] using hle
  · rw [(fixedTemplateStabilityNumber_eq_top_iff F).mpr h]
    exact le_top

/-- The definition gives the same approximation for any class assignments
whose proportions tend to the prescribed weights, including every bounded
rounding rule in the manuscript. -/
theorem StableRelativeTo.approximates_any_realizations
    {F : ∀ i, KGraph k (C i)} {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo F T) (hk : 0 < k)
    {n : ℕ → ℕ} {G : (j : ℕ) → KGraph k (Fin (n j))} (hG : NearExtremal F n G)
    (label : (i : Fin t) → (j : ℕ) → Fin (n j) → Fin (T i).classCount)
    (hlabel : ∀ i c, Tendsto (fun j => Palette.pushWeight (label i j)
      (WeightedKernel.uniformFinWeight (n j)) c) atTop (nhds ((T i).weight c))) :
    Tendsto (fun j => comparisonDistance (fun i => (T i).realize (label i j)) (G j))
      atTop (nhds 0) := by
  have hround (i : Fin t) : Tendsto (fun j => editDistance
      ((T i).realization (n j)) ((T i).realize (label i j))) atTop (nhds 0) :=
    (T i).tendsto_editDistance_realize_of_proportions hk hG.1
      (fun j => (T i).canonicalLabel (n j)) (label i)
      (fun c => ((T i).tendsto_canonicalLabel_proportions c).comp hG.1) (hlabel i)
  have hsum : Tendsto (fun j => ∑ i, editDistance
      ((T i).realization (n j)) ((T i).realize (label i j))) atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hround i)
  have hu := (hT.2 n G hG).add hsum
  rw [zero_add] at hu
  exact squeeze_zero (fun _ => comparisonDistance_nonneg _ _) (fun j =>
    comparisonDistance_change_comparisons_le _ _ (G j) hT.1) hu

end SingletonTransfer.Structure
