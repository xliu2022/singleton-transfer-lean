module

public import SingletonTransfer.Structure.ExtremalProfileRealization
public import SingletonTransfer.Structure.TemplateRetention
public import SingletonTransfer.Structure.SamplingProfileRealization

/-!
# A finite stable template list describes the entire extremal profile space

Every extremal finite-limit profile has an actual near-extremal realizing
sequence. Stability and a constant-index subsequence identify its profile
with an actually approached template. No measurable inverse representation
theorem is used.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon Filter Set
open scoped Topology

attribute [local instance] Classical.propDecidable

universe u
variable {k t : ℕ} {ι : Type u}

/-- An approached finite template represents an actual point of the full
extremal profile space. -/
theorem ApproachedTemplate.profile_mem_extremalProfiles
    (F : ι → FiniteGraph k) (hk : 0 < k) {T : FiniteWeightedTemplate k}
    (hT : ApproachedTemplate (fun i => (F i).2) T) : T.profile ∈ extremalProfiles F := by
  obtain ⟨hfree, hext⟩ := hT.kernel_extremal
  have h := T.kernel.homProfile_mem_extremalProfiles hk F T.measure hfree hext
  have he : T.kernel.homProfile T.measure = T.profile := by
    funext A
    exact Subtype.ext (T.kernel_homDensity_profile A)
  rwa [he] at h

variable [Fintype ι]

/-- Every extremal profile equals the profile of one actually approached
member of any finite stable template list. -/
theorem StableRelativeTo.exists_approached_template_profile
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo (fun i => (F i).2) T)
    {p : HomProfile k} (hp : p ∈ extremalProfiles F) :
    ∃ a : Fin t, ApproachedTemplate (fun i => (F i).2) (T a) ∧ p = (T a).profile := by
  obtain ⟨N, G, _, hG, _, hlim⟩ :=
    exists_nearExtremal_approximating_sequence_of_profile F hk hF hp
  choose selected hselected using fun j => exists_comparisonDistance_eq
    (fun a => (T a).realization (N j)) (G j) hT.1
  have hd : Tendsto (fun j => editDistance (G j) ((T (selected j)).realization (N j)))
      atTop (𝓝 0) := (hT.2 N G hG).congr hselected
  have hfreq : ∃ a : Fin t, ∃ᶠ j in atTop, selected j = a :=
    Filter.frequently_exists.mp
      ((Filter.Eventually.of_forall (fun j => ⟨selected j, rfl⟩)).frequently)
  obtain ⟨a, ha⟩ := hfreq
  obtain ⟨φ, hφ, hfixed⟩ := extraction_of_frequently_atTop ha
  have hGφ : NearExtremal (fun i => (F i).2) (N ∘ φ) (fun j => G (φ j)) :=
    ⟨hG.1.comp hφ.tendsto_atTop, fun j => hG.2.1 (φ j), hG.2.2.comp hφ.tendsto_atTop⟩
  have hdφ : Tendsto (fun j => editDistance (G (φ j)) ((T a).realization (N (φ j))))
      atTop (𝓝 0) := by
    apply (hd.comp hφ.tendsto_atTop).congr
    intro j
    exact congrArg (fun a => editDistance (G (φ j)) ((T a).realization (N (φ j)))) (hfixed j)
  refine ⟨a, ⟨N ∘ φ, fun j => G (φ j), hGφ, hdφ⟩, ?_⟩
  funext A
  apply Subtype.ext
  exact tendsto_nhds_unique ((hlim A).comp hφ.tendsto_atTop)
    ((T a).tendsto_finiteHomDensity_of_approach A (N ∘ φ) (fun j => G (φ j)) hGφ.1 hdφ)

/-- Precisely the actually approached entries are needed; discarded entries
make no assertion about the extremal space. -/
theorem StableRelativeTo.extremalProfiles_eq_approached_profiles
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo (fun i => (F i).2) T) :
    extremalProfiles F = {p | ∃ a : Fin t,
      ApproachedTemplate (fun i => (F i).2) (T a) ∧ (T a).profile = p} := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, he⟩ := hT.exists_approached_template_profile F hk hF hp
    exact ⟨a, ha, he.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha.profile_mem_extremalProfiles F (by omega)

/-- The entire extremal profile space is exactly the finite range of the
retained template profiles. -/
theorem StableRelativeTo.extremalProfiles_eq_retained_range
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo (fun i => (F i).2) T) :
    extremalProfiles F = Set.range (fun a =>
      (retainedTemplates (fun i => (F i).2) T a).profile) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, he⟩ := hT.exists_approached_template_profile F hk hF hp
    let s : approachedIndices (fun i => (F i).2) T :=
      ⟨a, (mem_approachedIndices _ T a).mpr ha⟩
    let b := Finset.equivFinOfCardEq (s := approachedIndices (fun i => (F i).2) T) rfl s
    refine ⟨b, ?_⟩
    simpa only [retainedTemplates, b, Equiv.symm_apply_apply, s] using he.symm
  · rintro ⟨a, rfl⟩
    exact (retainedTemplate_approached (fun i => (F i).2) T a).profile_mem_extremalProfiles
      F (by omega)

theorem StableRelativeTo.extremalProfiles_finite
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {T : Fin t → FiniteWeightedTemplate k}
    (hT : StableRelativeTo (fun i => (F i).2) T) : (extremalProfiles F).Finite := by
  rw [hT.extremalProfiles_eq_retained_range F hk hF]
  exact Set.finite_range _

end SingletonTransfer.Structure
