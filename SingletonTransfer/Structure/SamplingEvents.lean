module

public import SingletonTransfer.Structure.SamplingKernelMeasure
public import SingletonTransfer.Hypergraph.EdgeDensity

/-! # Measurability of every property of a finite sampled graph -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Set

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

theorem measurableSet_sampleGraph_eq (W : Hypergraphon k Ω) (Q : KGraph k V) :
    MeasurableSet {x : SampleSpace k V Ω | W.sampleGraph x = Q} := by
  have heq : {x : SampleSpace k V Ω | W.sampleGraph x = Q} =
      ⋂ e : Finset V, {x | W.sampleEdgeIndicator e x = if e ∈ Q.edges then (1 : ℝ) else 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hx e
      rw [sampleEdgeIndicator_eq, hx]
    · intro hx
      apply KGraph.ext
      ext e
      have he := hx e
      rw [sampleEdgeIndicator_eq] at he
      by_cases h1 : e ∈ (W.sampleGraph x).edges <;> by_cases h2 : e ∈ Q.edges <;>
        simp_all only [ite_true, ite_false, one_ne_zero, zero_ne_one]
  rw [heq]
  exact MeasurableSet.iInter (fun e => measurableSet_eq_fun (W.measurable_sampleEdgeIndicator e)
    measurable_const)

/-- The finite graph may be tested by any predicate, including root-class membership. -/
theorem measurableSet_sampleGraph_property (W : Hypergraphon k Ω) (P : KGraph k V → Prop) :
    MeasurableSet {x : SampleSpace k V Ω | P (W.sampleGraph x)} := by
  have heq : {x : SampleSpace k V Ω | P (W.sampleGraph x)} =
      ⋃ Q : {Q : KGraph k V // P Q}, {x | W.sampleGraph x = Q.val} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨W.sampleGraph x, h⟩, rfl⟩
    · rintro ⟨Q, hQ⟩
      rw [hQ]
      exact Q.property
  rw [heq]
  exact MeasurableSet.iUnion (fun Q => W.measurableSet_sampleGraph_eq Q.val)

end SingletonTransfer.Structure.Hypergraphon
