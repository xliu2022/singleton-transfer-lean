module

public import SingletonTransfer.Structure.SamplingFirstMoment
public import SingletonTransfer.Structure.ExtremalProfiles

/-!
# Forbidden-free samples and the extremal upper bound for a kernel

A zero forbidden homomorphism density makes every injective occurrence have
probability zero. The genuine samples are consequently forbidden-free almost
surely. Integrating the finite extremal bound and taking first moments proves
that a forbidden-free kernel has edge density at most the ordinary Turán density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter KGraph Set
open scoped ENNReal BigOperators Topology

universe u v
variable {k n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- A zero density excludes every labelled embedding from almost every sample. -/
theorem ae_sampleGraph_free (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : W.homDensity μ A.2 = 0) :
    ∀ᵐ x : SampleSpace k (Fin n) Ω ∂sampleMeasure μ, (W.sampleGraph x).Free A.2 := by
  classical
  have hmap (f : Fin A.1 ↪ Fin n) :
      ∀ᵐ x ∂sampleMeasure μ, W.homMapIndicator A.2 f x = 0 := by
    apply (integral_eq_zero_iff_of_nonneg
      (fun x => (W.homMapIndicator_range A.2 f x).1)
      (W.integrable_homMapIndicator A.2 f μ)).mp
    rw [W.integral_homMapIndicator_of_injective A.2 f μ, hA]
  filter_upwards [ae_all_iff.mpr hmap] with x hx
  rintro ⟨e⟩
  have he := hx (⟨e, e.injective⟩ : Fin A.1 ↪ Fin n)
  rw [homMapIndicator_eq] at he
  have hp : ∀ s ∈ A.2.edges, s.image (⟨e, e.injective⟩ : Fin A.1 ↪ Fin n) ∈
      (W.sampleGraph x).edges := e.map_edge
  simp only [ite_eq_left hp] at he
  norm_num at he

/-- Countably many zero forbidden coordinates can be excluded simultaneously. -/
theorem ae_sampleGraph_freeFamily {ι : Type v} [Countable ι]
    (W : Hypergraphon k Ω) (F : ι → FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : ∀ i, W.homDensity μ (F i).2 = 0) :
    ∀ᵐ x : SampleSpace k (Fin n) Ω ∂sampleMeasure μ,
      FreeFamily (fun i => (F i).2) (W.sampleGraph x) :=
  ae_all_iff.mpr (fun i => W.ae_sampleGraph_free (F i) μ (hF i))

theorem homIntegrand_edgeGraph (W : Hypergraphon k Ω) (x : Coordinates k (Fin k) Ω) :
    W.homIntegrand (edgeGraph k) x = W.value x := by
  classical
  have heq (e : (edgeGraph k).edges) : e.val = Finset.univ :=
    Finset.mem_singleton.mp e.property
  let e : (edgeGraph k).edges := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  have hsub : Subsingleton (edgeGraph k).edges := ⟨fun a b => Subtype.ext
    ((heq a).trans (heq b).symm)⟩
  let _ := hsub
  rw [homIntegrand, Fintype.prod_subsingleton _ e]
  rw [edgeValue_eq_of_enumeration W _ (Function.Embedding.refl _) (by
    change Finset.univ.image (fun i : Fin k => i) = Finset.univ
    simp)]
  congr 1
  ext s <;> simp [restrict, mapAuxFace]

/-- The actual one-edge kernel coordinate is its edge density. -/
theorem homDensity_edgeGraph (W : Hypergraphon k Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    W.homDensity μ (edgeGraph k) = W.edgeDensity μ := by
  simp only [homDensity, edgeDensity, homIntegrand_edgeGraph]

/-- Every zero-forbidden kernel obeys the ordinary finite extremal upper bound
after taking the limit over its genuine random samples. -/
theorem edgeDensity_le_ordinaryDensity {ι : Type v} [Countable ι]
    (W : Hypergraphon k Ω) (F : ι → FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFedge : ∀ i, (F i).2.edges.Nonempty)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0) :
    W.edgeDensity μ ≤ OrdinaryDensity.density (fun i => (F i).2) := by
  have hlim := W.tendsto_integral_finiteHomDensity_sample (edgeTest k) μ id tendsto_id
  change Tendsto _ atTop (𝓝 (W.homDensity μ (edgeGraph k))) at hlim
  rw [homDensity_edgeGraph] at hlim
  apply le_of_tendsto_of_tendsto hlim (OrdinaryDensity.tendsto_finiteDensity hFedge)
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hbound : ∀ᵐ x : SampleSpace k (Fin n) Ω ∂sampleMeasure μ,
      finiteHomDensity (edgeTest k) (W.sampleGraph x) ≤
        OrdinaryDensity.finiteDensity (fun i => (F i).2) n := by
    filter_upwards [W.ae_sampleGraph_freeFamily F μ hF] with x hx
    rw [finiteHomDensity_edgeTest]
    exact ((W.sampleGraph x).uniformValue_le_edgeDensity (by simpa using (show 0 < n by omega))
      (by simpa using (show k ≤ n by omega))).trans
        (OrdinaryDensity.edgeDensity_le_finiteDensity _ hx)
  simpa using integral_mono_ae (W.integrable_finiteHomDensity_sample (edgeTest k) μ)
    (integrable_const (OrdinaryDensity.finiteDensity (fun i => (F i).2) n)) hbound

end SingletonTransfer.Structure.Hypergraphon
