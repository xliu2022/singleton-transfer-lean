module

public import SingletonTransfer.Structure.TemplateApproach
public import SingletonTransfer.Density.OrdinaryExtremal
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Retaining exactly the templates actually approached by near-extremal graphs

In a finite stable list, discarded templates cannot keep supplying the
closest comparison along an infinite subsequence. The retained list is
nonempty and still describes every near-extremal sequence.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open Filter KGraph
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {k t : ℕ} {ι : Type u} {C : ι → Type v}

def approachedIndices (F : ∀ i, KGraph k (C i)) (T : Fin t → FiniteWeightedTemplate k) :
    Finset (Fin t) := Finset.univ.filter (fun i => ApproachedTemplate F (T i))

@[simp] theorem mem_approachedIndices (F : ∀ i, KGraph k (C i))
    (T : Fin t → FiniteWeightedTemplate k) (i : Fin t) :
    i ∈ approachedIndices F T ↔ ApproachedTemplate F (T i) := by
  simp only [approachedIndices, Finset.mem_filter, Finset.mem_univ, true_and]

def retainedTemplates (F : ∀ i, KGraph k (C i)) (T : Fin t → FiniteWeightedTemplate k) :
    Fin (approachedIndices F T).card → FiniteWeightedTemplate k :=
  fun i => T (((Finset.equivFinOfCardEq (s := approachedIndices F T) rfl).symm i).val)

theorem retainedTemplate_approached (F : ∀ i, KGraph k (C i))
    (T : Fin t → FiniteWeightedTemplate k) (i : Fin (approachedIndices F T).card) :
    ApproachedTemplate F (retainedTemplates F T i) :=
  (mem_approachedIndices F T _).mp
    ((Finset.equivFinOfCardEq (s := approachedIndices F T) rfl).symm i).property

theorem eventually_approached_of_selected
    {F : ∀ i, KGraph k (C i)} (T : Fin t → FiniteWeightedTemplate k)
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (N j)))
    (hG : NearExtremal F N G) (selected : ℕ → Fin t)
    (hd : Tendsto (fun j => editDistance (G j) ((T (selected j)).realization (N j)))
      atTop (nhds 0)) :
    ∀ᶠ j in atTop, ApproachedTemplate F (T (selected j)) := by
  have hfreq (i : Fin t) (hf : ∃ᶠ j in atTop, selected j = i) : ApproachedTemplate F (T i) := by
    obtain ⟨φ, hφ, hi⟩ := extraction_of_frequently_atTop hf
    refine ⟨N ∘ φ, fun j => G (φ j),
      ⟨hG.1.comp hφ.tendsto_atTop, fun j => hG.2.1 (φ j),
        hG.2.2.comp hφ.tendsto_atTop⟩, ?_⟩
    apply (hd.comp hφ.tendsto_atTop).congr
    intro j
    exact congrArg
      (fun i => editDistance (G (φ j)) ((T i).realization (N (φ j)))) (hi j)
  have heach (i : Fin t) : ∀ᶠ j in atTop,
      selected j = i → ApproachedTemplate F (T i) := by
    by_cases hi : ApproachedTemplate F (T i)
    · exact Filter.Eventually.of_forall (fun _ _ => hi)
    · have hn : ¬∃ᶠ j in atTop, selected j = i := fun h => hi (hfreq i h)
      exact (not_frequently.mp hn).mono (fun _ hj hji => (hj hji).elim)
  filter_upwards [(Filter.eventually_all).mpr heach] with j hj
  exact hj (selected j) rfl

theorem StableRelativeTo.retained_approximates
    {F : ∀ i, KGraph k (C i)} {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo F T)
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (N j))) (hG : NearExtremal F N G) :
    Tendsto (fun j => comparisonDistance
      (fun i => (retainedTemplates F T i).realization (N j)) (G j)) atTop (nhds 0) := by
  choose selected hselected using fun j => exists_comparisonDistance_eq
    (fun i => (T i).realization (N j)) (G j) hT.1
  have hd : Tendsto (fun j => editDistance (G j) ((T (selected j)).realization (N j)))
      atTop (nhds 0) := by
    exact (hT.2 N G hG).congr hselected
  have hevent := eventually_approached_of_selected T G hG selected hd
  apply squeeze_zero' (Filter.Eventually.of_forall (fun j => comparisonDistance_nonneg _ _))
    _ (hT.2 N G hG)
  filter_upwards [hevent] with j hj
  let s : approachedIndices F T := ⟨selected j, (mem_approachedIndices F T _).mpr hj⟩
  let i := Finset.equivFinOfCardEq (s := approachedIndices F T) rfl s
  have he : retainedTemplates F T i = T (selected j) := by
    simp only [retainedTemplates, i, Equiv.symm_apply_apply, s]
  have hle := comparisonDistance_le
    (fun a => (retainedTemplates F T a).realization (N j)) (G j) i
  rw [he, ← hselected j] at hle
  exact hle

theorem exists_nearExtremal_sequence (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    ∃ G : (n : ℕ) → KGraph k (Fin n), NearExtremal F id G := by
  choose G hfree heq using fun n => OrdinaryDensity.finiteDensity_attained hF n
  refine ⟨G, tendsto_id, hfree, ?_⟩
  apply tendsto_uniformValue_of_edgeDensity id G tendsto_id
  simpa only [heq] using OrdinaryDensity.tendsto_finiteDensity hF

theorem StableRelativeTo.approachedIndices_nonempty
    {F : ∀ i, KGraph k (C i)} {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo F T) (hF : ∀ i, (F i).edges.Nonempty) :
    (approachedIndices F T).Nonempty := by
  obtain ⟨G, hG⟩ := exists_nearExtremal_sequence F hF
  choose selected hselected using fun j => exists_comparisonDistance_eq
    (fun i => (T i).realization j) (G j) hT.1
  have hd : Tendsto (fun j => editDistance (G j) ((T (selected j)).realization j))
      atTop (nhds 0) := by
    have he := hT.2 id G hG
    change Tendsto (fun j => comparisonDistance (fun i => (T i).realization j) (G j))
      atTop (nhds 0) at he
    exact he.congr hselected
  obtain ⟨j, hj⟩ := (eventually_approached_of_selected T G hG selected hd).exists
  exact ⟨selected j, (mem_approachedIndices F T _).mpr hj⟩

theorem StableRelativeTo.retained
    {F : ∀ i, KGraph k (C i)} {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo F T) (hF : ∀ i, (F i).edges.Nonempty) :
    StableRelativeTo F (retainedTemplates F T) :=
  ⟨Finset.card_pos.mpr (hT.approachedIndices_nonempty hF),
    fun _ G hG => hT.retained_approximates G hG⟩

theorem card_approachedIndices_le (F : ∀ i, KGraph k (C i))
    (T : Fin t → FiniteWeightedTemplate k) : (approachedIndices F T).card ≤ t := by
  simpa only [Fintype.card_fin] using Finset.card_le_univ (approachedIndices F T)

end SingletonTransfer.Structure
