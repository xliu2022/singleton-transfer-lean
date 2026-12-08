module

public import SingletonTransfer.Structure.PairCoveredTemplateRecovery
public import SingletonTransfer.Structure.TemplateProfileEdit
public import SingletonTransfer.Palette.Lagrangian

/-!
# Recovering the positive template weights after finite partition recovery

The empirical class proportions lie in a finite-dimensional compact simplex.
A zero limiting weight would annihilate the supporting graph's self-density,
because every self-homomorphism is bijective. Thus every limiting proportion
vector is positive and defines a genuine finite template. Equality of its
actual profile with the target then gives vanishing edit distance by the
proved finite-template profile/edit equivalence.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {k m N : ℕ}

namespace FiniteWeightedTemplate

theorem realize_eq_graphClone (T : FiniteWeightedTemplate k)
    (P : KGraph k (Fin T.classCount)) (hpalette : T.palette = P.toPalette)
    (l : Fin N → Fin T.classCount) : T.realize l = P.clone l := by
  apply KGraph.ext
  ext e
  rw [T.mem_realize_iff, KGraph.mem_clone]
  constructor
  · rintro ⟨t, ht, hinj, rfl⟩
    refine ⟨tupleEdge_card t hinj, ?_⟩
    rw [hpalette] at ht
    exact (tupleEdge_comp l t) ▸ (mem_toPalette.mp ht)
  · rintro ⟨he, ht⟩
    refine ⟨enumerate e he, ?_, ?_, tupleEdge_enumerate e he⟩
    · rw [hpalette, mem_toPalette, tupleEdge_comp, tupleEdge_enumerate]
      exact ht
    · exact injective_of_tupleEdge_card ((congrArg Finset.card (tupleEdge_enumerate e he)).trans he)

end FiniteWeightedTemplate

namespace PairCoveredTemplate

theorem finiteHomDensity_graphClone (P : KGraph k (Fin m))
    (l : Fin N → Fin m) (A : FiniteGraph k) :
    finiteHomDensity A (P.clone l) =
      homDensity A.2.toPalette P.toPalette (pushWeight l (uniformFinWeight N)) := by
  unfold finiteHomDensity
  rw [toPalette_clone, homDensity_clone]

/-- No positive self-density can be supported on a proper subset of the
classes of a pair-covered simple template. -/
theorem homDensity_self_eq_zero_of_weight_zero (P : KGraph k (Fin m))
    (hP : PairCoveredOn P.toPalette Finset.univ) (w : Fin m → ℝ)
    {i : Fin m} (hi : w i = 0) : homDensity P.toPalette P.toPalette w = 0 := by
  unfold homDensity mass
  apply Finset.sum_eq_zero
  intro f hf
  let h : KGraph.Hom P P := KGraph.Hom.ofPalette ⟨f, mem_homFunctions.mp hf⟩
  obtain ⟨j, hj⟩ := (Finite.surjective_of_injective (hom_injective P hP h)) i
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  change w (h j) = 0
  rw [hj, hi]

/-- Compactness of the actual finite class weights supplies an edit-convergent
subsequence, without fixing a labeling or assuming weight uniqueness. -/
theorem exists_subsequence_edit_clone_to_template
    (T : FiniteWeightedTemplate k) (hk : 0 < k)
    (P : KGraph k (Fin T.classCount)) (hpalette : T.palette = P.toPalette)
    (hP : PairCoveredOn P.toPalette Finset.univ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hpos : ∀ j, 0 < n j)
    (l : (j : ℕ) → Fin (n j) → Fin T.classCount)
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (P.clone (l j)))
      atTop (𝓝 (T.profile A : ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => editDistance (P.clone (l (φ j))) (T.realization (n (φ j))))
        atTop (𝓝 0) := by
  obtain ⟨w, hw, φ, hφ, hweight⟩ :=
    isCompact_probabilityWeights.tendsto_subseq
      (fun j => (isProbabilityWeight_uniformFinWeight (hpos j)).pushWeight (l j))
  have hprofile : weightedHomProfile P.toPalette w hw = T.profile := by
    funext A
    apply Subtype.ext
    have hm := (continuous_homDensity A.2.toPalette P.toPalette).tendsto w |>.comp hweight
    have hm' : Tendsto (fun j => finiteHomDensity A (P.clone (l (φ j))))
        atTop (𝓝 (homDensity A.2.toPalette P.toPalette w)) := by
      simp only [finiteHomDensity_graphClone]
      convert hm using 1
      all_goals congr! 3
    exact tendsto_nhds_unique hm' ((hlim A).comp hφ.tendsto_atTop)
  have hwpos : ∀ i, 0 < w i := by
    intro i
    apply lt_of_le_of_ne (hw.1 i)
    intro hi
    have hz := homDensity_self_eq_zero_of_weight_zero P hP w hi.symm
    have he := congrArg (fun p : HomProfile k => (p ⟨T.classCount, P⟩ : ℝ)) hprofile
    change homDensity P.toPalette P.toPalette w = _ at he
    have hp := template_self_test_pos T P hpalette
    rw [← he, hz] at hp
    exact (lt_irrefl 0) hp
  let Q : FiniteWeightedTemplate k :=
    { classCount := T.classCount
      palette := P.toPalette
      symmetric := P.toPalette_symmetric
      weight := w
      positive := hwpos
      sum_one := hw.2 }
  have hQ : Q.profile = T.profile := hprofile
  have hNφ : Tendsto (fun j => n (φ j)) atTop atTop := hn.comp hφ.tendsto_atTop
  have hcoords (i : Fin Q.classCount) : Tendsto
      (fun j => pushWeight (l (φ j)) (uniformFinWeight (n (φ j))) i) atTop (𝓝 (Q.weight i)) :=
    (continuous_apply i).tendsto w |>.comp hweight
  have hfirst : Tendsto (fun j => editDistance
      (P.clone (l (φ j))) (Q.realization (n (φ j)))) atTop (𝓝 0) := by
    have h := Q.tendsto_editDistance_realize_of_proportions hk hNφ
      (fun j => l (φ j)) (fun j => Q.canonicalLabel (n (φ j))) hcoords
      (fun i => (Q.tendsto_canonicalLabel_proportions i).comp hNφ)
    change Tendsto (fun j => editDistance (Q.realize (l (φ j)))
      (Q.realization (n (φ j)))) atTop (𝓝 0) at h
    simpa only [Q.realize_eq_graphClone P rfl] using h
  have hsecond := Q.tendsto_editDistance_realization_of_profile_eq_of_tendsto
    T hk hQ (fun j => n (φ j)) hNφ
  refine ⟨φ, hφ, ?_⟩
  exact squeeze_zero (fun _ => editDistance_nonneg _ _)
    (fun j => editDistance_triangle (P.clone (l (φ j)))
      (Q.realization (n (φ j))) (T.realization (n (φ j))))
    (by simpa only [zero_add] using hfirst.add hsecond)

/-- Actual clones with the target profile approach the target's canonical
realizations in edit distance, even when their proportions vary. -/
theorem tendsto_edit_clone_to_template
    (T : FiniteWeightedTemplate k) (hk : 0 < k)
    (P : KGraph k (Fin T.classCount)) (hpalette : T.palette = P.toPalette)
    (hP : PairCoveredOn P.toPalette Finset.univ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (l : (j : ℕ) → Fin (n j) → Fin T.classCount)
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (P.clone (l j)))
      atTop (𝓝 (T.profile A : ℝ))) :
    Tendsto (fun j => editDistance (P.clone (l j)) (T.realization (n j)))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun j => ha.trans_le (editDistance_nonneg _ _))
  · intro b hb
    by_contra hbad
    have hfreq := (not_eventually.mp hbad).and_eventually
      (hn.eventually (eventually_ge_atTop 1))
    obtain ⟨φ, hφ, hbadφ⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, hψ, hedit⟩ := exists_subsequence_edit_clone_to_template
      T hk P hpalette hP (hn.comp hφ.tendsto_atTop)
      (fun j => (hbadφ j).2) (fun j => l (φ j))
      (fun A => (hlim A).comp hφ.tendsto_atTop)
    obtain ⟨j, hj⟩ := (hedit.eventually (gt_mem_nhds hb)).exists
    exact (hbadφ (ψ j)).1 hj

end PairCoveredTemplate
end SingletonTransfer.Structure
