module

public import SingletonTransfer.Structure.SamplingConcentration
public import SingletonTransfer.Structure.SamplingHomFree
public import SingletonTransfer.Structure.HypergraphonJoinHomFormula
public import Mathlib.Data.Finset.Preimage

/-!
# Genuine finite realization of measurable kernel profiles

Finite tests are exhausted countably. At each stage an actual sample is selected
which approximates all tests so far and obeys any prescribed almost-sure condition.
This proves kernel-to-finite realization, including hom-free near-extremal graph
sequences. No representation of an arbitrary abstract limit by a kernel is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter KGraph
open scoped Topology

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
attribute [local instance] Classical.propDecidable

/-- Actual samples can be chosen to approximate every finite test simultaneously,
while retaining an arbitrary almost-sure side condition at every selected order. -/
theorem exists_sample_approximating_sequence (hk : 0 < k) (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : (n : ℕ) → SampleSpace k (Fin n) Ω → Prop)
    (hP : ∀ n, ∀ᵐ x ∂sampleMeasure μ, P n x) :
    ∃ N : ℕ → ℕ, ∃ x : (j : ℕ) → SampleSpace k (Fin (N j)) Ω,
      (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧ (∀ j, P (N j) (x j)) ∧
        ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (W.sampleGraph (x j)))
          atTop (𝓝 (W.homDensity μ A.2)) := by
  let _ : Encodable (FiniteGraph k) := Encodable.ofCountable (FiniteGraph k)
  let tests : ℕ → Finset (FiniteGraph k) := fun j =>
    (Finset.range (j+1)).preimage Encodable.encode Encodable.encode_injective.injOn
  have hex (j : ℕ) : ∃ n, j+1 ≤ n ∧ 0 < n ∧ ∃ x : SampleSpace k (Fin n) Ω,
      P n x ∧ ∀ A ∈ tests j,
        |finiteHomDensity A (W.sampleGraph x) - W.homDensity μ A.2| < 1 / ((j+1 : ℕ) : ℝ) :=
    W.exists_sample_approximating_finite_tests hk μ (tests j) (by positivity) (j+1) P hP
  choose N hlarge hn x hxP hx using hex
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono hlarge (tendsto_add_atTop_nat 1)
  refine ⟨N, x, hn, hN, hxP, ?_⟩
  intro A
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hε : Tendsto (fun j : ℕ => (1 : ℝ) / ((j+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ hε
  filter_upwards [eventually_ge_atTop (Encodable.encode A)] with j hj
  have hA : A ∈ tests j := by
    simp only [tests, Finset.mem_preimage, Finset.mem_range]
    omega
  simpa only [Real.norm_eq_abs] using (hx j A hA).le

/-- Every actual kernel profile is a limit of profiles of concrete finite graphs. -/
theorem homProfile_mem_limitProfiles (hk : 0 < k) (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : W.homProfile μ ∈ limitProfiles k := by
  obtain ⟨N, x, hn, _, _, ht⟩ := W.exists_sample_approximating_sequence hk μ
    (fun _ _ => True) (fun _ => ae_of_all _ fun _ => trivial)
  have hprofile : Tendsto (fun j => finiteHomProfile (W.sampleGraph (x j)) (hn j))
      atTop (𝓝 (W.homProfile μ)) := by
    apply tendsto_pi_nhds.mpr
    intro A
    exact tendsto_subtype_rng.mpr (ht A)
  exact (isClosed_closure : IsClosed (limitProfiles k)).mem_of_tendsto hprofile
    (Filter.Eventually.of_forall fun j => finiteHomProfile_mem_limitProfiles _ (hn j))

variable {ι : Type v} [Countable ι]

/-- Kernel freeness is retained by every graph in the realizing sequence,
even for a countable forbidden family and homomorphisms with vertex identifications. -/
theorem exists_homFree_approximating_sequence (hk : 0 < k) (W : Hypergraphon k Ω)
    (F : ι → FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfree : ∀ i, W.homDensity μ (F i).2 = 0) :
    ∃ N : ℕ → ℕ, ∃ G : (j : ℕ) → KGraph k (Fin (N j)),
      (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
      (∀ j, HomFreeFamily (fun i => (F i).2) (G j)) ∧
        ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
          atTop (𝓝 (W.homDensity μ A.2)) := by
  obtain ⟨N, x, hn, hN, hfreeN, ht⟩ := W.exists_sample_approximating_sequence hk μ
    (fun _ x => HomFreeFamily (fun i => (F i).2) (W.sampleGraph x))
    (fun _ => W.ae_sampleGraph_homFreeFamily F μ hfree)
  exact ⟨N, fun j => W.sampleGraph (x j), hn, hN, hfreeN, ht⟩

omit [Countable ι] in
/-- A genuinely free extremal measurable kernel belongs to the finite extremal profile space. -/
theorem homProfile_mem_extremalProfiles (hk : 0 < k) (W : Hypergraphon k Ω)
    (F : ι → FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfree : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2)) :
    W.homProfile μ ∈ extremalProfiles F := by
  refine ⟨W.homProfile_mem_limitProfiles hk μ, hfree, ?_⟩
  change W.homDensity μ (edgeGraph k) = _
  rw [homDensity_edgeGraph, hext]

/-- The realizing finite graphs can themselves be chosen hom-free and near extremal. -/
theorem exists_nearExtremal_approximating_sequence (hk : 0 < k) (W : Hypergraphon k Ω)
    (F : ι → FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfree : ∀ i, W.homDensity μ (F i).2 = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun i => (F i).2)) :
    ∃ N : ℕ → ℕ, ∃ G : (j : ℕ) → KGraph k (Fin (N j)),
      NearExtremal (fun i => (F i).2) N G ∧ (∀ j, 0 < N j) ∧
        (∀ j, HomFreeFamily (fun i => (F i).2) (G j)) ∧
        ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
          atTop (𝓝 (W.homDensity μ A.2)) := by
  obtain ⟨N, G, hn, hN, hfreeN, ht⟩ := W.exists_homFree_approximating_sequence hk F μ hfree
  refine ⟨N, G, ⟨hN, fun j => (hfreeN j).free, ?_⟩, hn, hfreeN, ht⟩
  have h := ht (edgeTest k)
  change Tendsto _ atTop (𝓝 (W.homDensity μ (edgeGraph k))) at h
  simpa only [finiteHomDensity_edgeTest, homDensity_edgeGraph, hext] using h

end SingletonTransfer.Structure.Hypergraphon
