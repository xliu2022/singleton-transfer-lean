module

public import SingletonTransfer.Structure.SelectedAttachmentAnchor
public import SingletonTransfer.Structure.ZeroClassSampling

/-!
# Positive selected pair completions for prescribed zero classes

Each vertex is sampled from its prescribed positive zero class, allowing
arbitrarily many vertices with the same class label.  The actual conditional
pair density is positive almost surely at precisely the pairs selected by
different labels.  This follows from the true zero-class relation and the
stationary conditional pair kernel, with the shared pair coordinate retained.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set
open scoped unitInterval

universe u v w
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J] [DecidableEq J]
variable {V : Type w} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

omit [Countable J] [DecidableEq J] in
/-- Independent samples from distinct disjoint positive classes have no
common class, as an event in their actual product law. -/
theorem cond_zeroClasses_avoid_common_class
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (i j : J) (hij : i ≠ j) :
    ∀ᵐ p : Ω × Ω ∂(μ[|A i]).prod (μ[|A j]),
      ¬∃ l, p.1 ∈ A l ∧ p.2 ∈ A l := by
  let : IsProbabilityMeasure μ[|A i] := cond_isProbabilityMeasure (ne_of_gt (hpos i))
  let : IsProbabilityMeasure μ[|A j] := cond_isProbabilityMeasure (ne_of_gt (hpos j))
  have hi := (Measure.quasiMeasurePreserving_fst (μ := μ[|A i]) (ν := μ[|A j])).ae
    (ae_cond_mem (μ := μ) (hA i))
  have hj := (Measure.quasiMeasurePreserving_snd (μ := μ[|A i]) (ν := μ[|A j])).ae
    (ae_cond_mem (μ := μ) (hA j))
  filter_upwards [hi, hj] with p hi hj
  rintro ⟨l, hl, hl'⟩
  have hil : i = l := by
    by_contra h
    exact Set.disjoint_left.mp (hdisj h) hi hl
  have hjl : j = l := by
    by_contra h
    exact Set.disjoint_left.mp (hdisj h) hj hl'
  exact hij (hil.trans hjl.symm)

/-- Repeated class labels are permitted.  Exactly the pairs of different
labels have the positive actual completion probabilities needed by graphOn. -/
theorem ae_conditionalClass_selected_pair_positive
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (labels : V → J) :
    ∀ᵐ x : Coordinates (n+3) V Ω ∂coordinateMeasureWith (fun v => μ[|A (labels v)]),
      ∀ p ∈ PairAttachment.differentLabelPairs labels,
        0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
          (x.2 (PairAttachment.pairFace p)) := by
  let ν : V → Measure Ω := fun v => μ[|A (labels v)]
  let : ∀ v, IsProbabilityMeasure (ν v) :=
    fun v => cond_isProbabilityMeasure (ne_of_gt (hpos (labels v)))
  apply ae_all_iff.mpr
  intro p
  by_cases hp : p ∈ PairAttachment.differentLabelPairs labels
  · have hdiff := (PairAttachment.mem_differentLabelPairs labels p).mp hp
    have havoid := cond_zeroClasses_avoid_common_class μ A hA hpos hdisj
      (labels p.val.1) (labels p.val.2) hdiff
    have hpositive := W.ae_conditionalPairDensity_pos_of_no_common_class μ A hA hzero hstation
      (ν p.val.1) (ν p.val.2) cond_absolutelyContinuous cond_absolutelyContinuous havoid
    exact ((measurePreserving_pairCoordinate_with (n := n) ν p).quasiMeasurePreserving.ae
      hpositive).mono (fun _ hx _ => hx)
  · exact Filter.Eventually.of_forall (fun _ h => (hp h).elim)

end SingletonTransfer.Structure.Hypergraphon
