module

public import SingletonTransfer.Structure.PairCoveredTemplateWeights
public import SingletonTransfer.Structure.InfiniteTemplateStability
public import SingletonTransfer.Structure.ProfileKernelRepresentation
public import SingletonTransfer.Structure.KernelLimitExtremality
public import SingletonTransfer.Structure.ApproximationCompactness

/-!
# Genuine finite edit stability from a finite pair-covered kernel classification

The finite recovery theorem applies to every finite graph sequence converging
to an actual positive weighted template with pair-covered simple support.
It supplies edit convergence, not only equality of homomorphism profiles.
Profile compactness and the proved genuine hypergraphon representation then
convert a classification of actual extremal kernels into ordinary stability.
Actual free extremal supports and distinct profiles give the exact minimum
comparison number.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Palette WeightedKernel Filter MeasureTheory
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

universe u v
variable {k t : ℕ} {ι : Type u} {C : ι → Type v}

namespace FiniteWeightedTemplate

/-- Hom-density convergence to a genuine pair-covered finite template implies
actual finite edit convergence to its canonical rounded realizations. -/
theorem tendsto_editDistance_of_pairCovered_homLimit
    (T : FiniteWeightedTemplate k) (hk : 0 < k)
    (P : KGraph k (Fin T.classCount)) (hpalette : T.palette = P.toPalette)
    (hP : PairCoveredOn P.toPalette Finset.univ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
      atTop (𝓝 (T.profile A : ℝ))) :
    Tendsto (fun j => editDistance (G j) (T.realization (n j))) atTop (𝓝 0) := by
  let i₀ : Fin T.classCount := ⟨0, T.classCount_pos⟩
  let l (j : ℕ) := PairCoveredTemplate.selectedLabel P i₀ (G j)
  have hlabels : Tendsto (fun j => labeledEditDistance (G j) (P.clone (l j)))
      atTop (𝓝 0) :=
    PairCoveredTemplate.tendsto_edit_selectedLabel T P hpalette hP i₀ G
      (hn.eventually (eventually_ge_atTop 1)) hlim
  have hfirst : Tendsto (fun j => editDistance (G j) (P.clone (l j))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => editDistance_nonneg _ _)
      (fun _ => editDistance_le_labeled _ _) hlabels
  have hclone : ∀ A : FiniteGraph k,
      Tendsto (fun j => finiteHomDensity A (P.clone (l j)))
        atTop (𝓝 (T.profile A : ℝ)) :=
    fun A => tendsto_finiteHomDensity_of_editDistance A n G
      (fun j => P.clone (l j)) hn hfirst (hlim A)
  have hsecond := PairCoveredTemplate.tendsto_edit_clone_to_template
    T hk P hpalette hP hn l hclone
  exact squeeze_zero (fun _ => editDistance_nonneg _ _)
    (fun j => editDistance_triangle (G j) (P.clone (l j)) (T.realization (n j)))
    (by simpa only [zero_add] using hfirst.add hsecond)

end FiniteWeightedTemplate

variable [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The classification input concerns only actual free maximum hypergraphons.
The edit stability conclusion is proved using finite recovery; it is not
included in the classification hypothesis. -/
theorem stableRelativeTo_of_pairCovered_kernel_classification
    (F : ∀ i, KGraph k (C i)) (hk : 0 < k) (ht : 0 < t)
    (T : Fin t → FiniteWeightedTemplate k)
    (P : ∀ a, KGraph k (Fin (T a).classCount))
    (hpalette : ∀ a, (T a).palette = (P a).toPalette)
    (hP : ∀ a, PairCoveredOn (P a).toPalette Finset.univ)
    (hclass : ∀ W : Hypergraphon k I,
      (∀ i, W.homDensity (volume : Measure I) (F i) = 0) →
      W.edgeDensity (volume : Measure I) = OrdinaryDensity.density F →
      ∃ a, W.homProfile (volume : Measure I) = (T a).profile) :
    StableRelativeTo F T := by
  have hseq : SequentialApproximation F
      (fun ε n G => comparisonDistance (fun a => (T a).realization n) G < ε) := by
    apply sequentialApproximation_of_homConvergent
    intro N G hG p hp hlim ε hε
    obtain ⟨W, hW⟩ := exists_hypergraphon_of_mem_limitProfiles p hp
    have hkernel : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
        atTop (𝓝 (W.homDensity (volume : Measure I) A.2)) := by
      intro A
      have he := congrArg Subtype.val (congrFun hW A)
      change W.homDensity (volume : Measure I) A.2 = (p A : ℝ) at he
      rw [he]
      exact hlim A
    obtain ⟨hfree, hext⟩ := W.kernel_limit_extremal (volume : Measure I) F G hG hkernel
    obtain ⟨a, ha⟩ := hclass W hfree hext
    have hpT : p = (T a).profile := hW.symm.trans ha
    have hTlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
        atTop (𝓝 ((T a).profile A : ℝ)) := by
      intro A
      rw [← hpT]
      exact hlim A
    have hedit := (T a).tendsto_editDistance_of_pairCovered_homLimit hk
      (P a) (hpalette a) (hP a) hG.1 G hTlim
    filter_upwards [hedit.eventually (gt_mem_nhds hε)] with j hj
    exact (comparisonDistance_le (fun a => (T a).realization (N j)) (G j) a).trans_lt hj
  refine ⟨ht, ?_⟩
  intro N G hG
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le (comparisonDistance_nonneg _ _))
  · intro ε hε
    exact hseq N G hG ε hε

/-- In particular the canonical actual finite graphs give an ordinary
comparison list with the required number of entries. -/
theorem stableWith_of_pairCovered_kernel_classification
    (F : ∀ i, KGraph k (C i)) (hk : 0 < k) (ht : 0 < t)
    (T : Fin t → FiniteWeightedTemplate k)
    (P : ∀ a, KGraph k (Fin (T a).classCount))
    (hpalette : ∀ a, (T a).palette = (P a).toPalette)
    (hP : ∀ a, PairCoveredOn (P a).toPalette Finset.univ)
    (hclass : ∀ W : Hypergraphon k I,
      (∀ i, W.homDensity (volume : Measure I) (F i) = 0) →
      W.edgeDensity (volume : Measure I) = OrdinaryDensity.density F →
      ∃ a, W.homProfile (volume : Measure I) = (T a).profile) :
    StableWith F t :=
  (stableRelativeTo_of_pairCovered_kernel_classification F hk ht T P hpalette hP hclass).stableWith

/-- Distinct genuine free extremal templates attain exactly the classified
finite stability number. Every lower-bound sequence is constructed from its
actual supporting graph; no approach or stability assumption is needed. -/
theorem stabilityNumber_eq_of_pairCovered_extremal_templates
    (F : ∀ i, KGraph k (C i)) (hk : 0 < k) (ht : 0 < t)
    (T : Fin t → FiniteWeightedTemplate k)
    (P : ∀ a, KGraph k (Fin (T a).classCount))
    (hpalette : ∀ a, (T a).palette = (P a).toPalette)
    (hP : ∀ a, PairCoveredOn (P a).toPalette Finset.univ)
    (hfree : ∀ a, HomFreeFamily F (P a))
    (hvalue : ∀ a, weightedValue (P a).toPalette (T a).weight = OrdinaryDensity.density F)
    (hinj : Function.Injective (fun a => (T a).profile))
    (hclass : ∀ W : Hypergraphon k I,
      (∀ i, W.homDensity (volume : Measure I) (F i) = 0) →
      W.edgeDensity (volume : Measure I) = OrdinaryDensity.density F →
      ∃ a, W.homProfile (volume : Measure I) = (T a).profile) :
    stabilityNumber F = (t : ℕ∞) :=
  stabilityNumber_eq_of_distinct_template_list F T
    (stableRelativeTo_of_pairCovered_kernel_classification F hk ht T P hpalette hP hclass)
    hinj (fun a => (T a).realizations_nearExtremal_of_graph_extremal
      (P a) (hpalette a) F (hfree a) (hvalue a))

end SingletonTransfer.Structure
