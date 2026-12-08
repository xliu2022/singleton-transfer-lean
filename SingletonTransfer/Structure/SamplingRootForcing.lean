module

public import SingletonTransfer.Structure.SamplingExtremalClasses
public import SingletonTransfer.Structure.RootOmission
public import SingletonTransfer.Structure.SamplingInjectiveWith
public import SingletonTransfer.Structure.SamplingTestVanishing

/-! # Near-extremal transversal samples have precisely their class labels as roots -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open Palette

universe u v w z
variable {n q : ℕ} {L : Type u} {D : Type v}
  [Fintype L] [Fintype D] [DecidableEq L] [DecidableEq D]
variable {ι : Type w} {C : ι → Type z}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The positive root-omission gap forces all `q` prescribed heavy labels
into every root set. The remaining residual vertices are therefore hom-free. -/
theorem no_residual_hom_of_heavy_rootClass
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : n+3 ≤ q) (hthreshold : (n+1)*(n+2) < q)
    {center w : ℝ} (hc : center ∈ Set.Ioo (0 : ℝ) 1)
    (hslope : phiObjectiveSlope q (n+3) (OrdinaryDensity.density F) center = 0)
    (hw : 0 < w) (hcard : Fintype.card L = q)
    (Q : KGraph (n+3) (L ⊕ D)) (weights : L ⊕ D → ℝ)
    (hprob : IsProbabilityWeight weights) (hheavy : ∀ l, w ≤ weights (Sum.inl l))
    (hroot : RootClass (fun i => (F i).toPalette) q Q.toPalette)
    (hgap : phi q (n+3) (OrdinaryDensity.density F) - weightedValue Q.toPalette weights <
      rootOmissionGap q n center w)
    (i : ι) (f : KGraph.Hom (F i) Q) (hres : ∀ v, ∃ d, f v = Sum.inr d) : False := by
  classical
  obtain ⟨R, hR, _, hdef⟩ := hroot
  have hcap : lagrangian (Q.toPalette.induce Rᶜ) ≤ OrdinaryDensity.density F :=
    (lagrangian_le_ordinaryDeficientCapacity hdef (Q.toPalette_rainbow.induce _)
      (Q.toPalette_symmetric.induce _)).trans
        (OrdinaryDensity.ordinaryDeficientCapacity_le_density F hF)
  let T : Finset (L ⊕ D) := Finset.univ.map Function.Embedding.inl
  have hT : T ⊆ R := by
    intro v hv
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hv
    exact heavy_vertex_mem_roots_of_small_deficit hq hthreshold
      (OrdinaryDensity.density_le_one hF) hc hslope Q.toPalette Q.toPalette_rainbow R hR
      hprob hcap hw hgap (hheavy l)
  have hEq : T = R := Finset.eq_of_subset_of_card_le hT (by
    simpa only [T, Finset.card_map, Finset.card_univ, hcard] using hR)
  apply hdef i
  refine ⟨f.toPalette.toInduce Rᶜ (fun v => Finset.mem_compl.mpr ?_)⟩
  obtain ⟨d, hd⟩ := hres v
  change f v ∉ R
  rw [← hEq, hd]
  simp [T]

namespace Hypergraphon

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual prescribed-copy indicator is zero when its vertices are
all residual labels in a high-density root-class sample. -/
theorem homMapIndicator_zero_of_heavy_rootClass
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : n+3 ≤ q) (hthreshold : (n+1)*(n+2) < q)
    {center w : ℝ} (hc : center ∈ Set.Ioo (0 : ℝ) 1)
    (hslope : phiObjectiveSlope q (n+3) (OrdinaryDensity.density F) center = 0)
    (hw : 0 < w) (hcard : Fintype.card L = q)
    (W : Hypergraphon (n+3) Ω) (x : SampleSpace (n+3) (L ⊕ D) Ω)
    (weights : L ⊕ D → ℝ) (hprob : IsProbabilityWeight weights)
    (hheavy : ∀ l, w ≤ weights (Sum.inl l))
    (hroot : RootClass (fun i => (F i).toPalette) q (W.sampleGraph x).toPalette)
    (hgap : phi q (n+3) (OrdinaryDensity.density F) -
      weightedValue (W.sampleGraph x).toPalette weights < rootOmissionGap q n center w)
    (i : ι) (f : C i → L ⊕ D) (hres : ∀ v, ∃ d, f v = Sum.inr d) :
    W.homMapIndicator (F i) f x = 0 := by
  rw [homMapIndicator_eq]
  apply ite_eq_right
  intro hf
  exact no_residual_hom_of_heavy_rootClass F hF hq hthreshold hc hslope hw hcard
    (W.sampleGraph x) weights hprob hheavy hroot hgap i ⟨f, hf⟩ hres

end Hypergraphon
end SingletonTransfer.Structure
