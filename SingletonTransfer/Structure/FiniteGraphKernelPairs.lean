module

public import SingletonTransfer.Structure.FiniteGraphKernel
public import SingletonTransfer.Structure.PairMomentPattern
public import SingletonTransfer.Structure.HypergraphonKernel
public import SingletonTransfer.Hypergraph.CategoricalProduct

/-! # Finite pair degrees are the actual pair kernel of the finite graph -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory KGraph Hypergraphon
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

variable {m N : ℕ}

/-- The equality includes the diagonal and every repeated completion:
those tuples have zero edge indicator in the original simple graph. -/
theorem finiteGraphTemplate_pairKernel (G : KGraph (m + 2) (Fin N)) (hN : 0 < N)
    (x y : Fin N) :
    (finiteGraphTemplate G hN).kernel.pairKernel (finiteGraphTemplate G hN).measure x y =
      G.normalizedPairDegree x y := by
  have hvalue (z : PairCompletion m (Fin N)) :
      (if Fin.cons x (Fin.cons y z.1) ∈ G.toPalette.tuples then (1 : ℝ) else 0) =
        if z.1 ∈ (pairLink G x y).toPalette.tuples then (1 : ℝ) else 0 := by
    have he : Fin.cons x (Fin.cons y z.1) ∈ G.toPalette.tuples ↔
        z.1 ∈ (pairLink G x y).toPalette.tuples := by
      rw [mem_toPalette, tupleEdge_cons, tupleEdge_cons]
      exact (mem_pairLink_tuple_iff G x y z.1).symm
    by_cases h : z.1 ∈ (pairLink G x y).toPalette.tuples
    · simp only [ite_eq_left h, ite_eq_left (he.mpr h)]
    · simp only [ite_eq_right h, ite_eq_right (fun hh => h (he.mp hh))]
  change (∫ z : PairCompletion m (Fin N),
    (if Fin.cons x (Fin.cons y z.1) ∈ G.toPalette.tuples then (1 : ℝ) else 0)
      ∂pairCompletionMeasure (finiteGraphTemplate G hN).measure) = _
  simp_rw [hvalue]
  have hfst := integral_fun_fst
    (μ := Measure.pi (fun _ : Fin m => (finiteGraphTemplate G hN).measure))
    (ν := Measure.pi (fun _ : AuxFace (m+2) (Fin (m+2)) => (volume : Measure I)))
    (fun z : Fin m → Fin N => if z ∈ (pairLink G x y).toPalette.tuples then (1 : ℝ) else 0)
  rw [probReal_univ, one_smul] at hfst
  refine hfst.trans ?_
  refine ((finiteGraphTemplate G hN).integral_pi_measure
    (fun z : Fin m → Fin N => if z ∈ (pairLink G x y).toPalette.tuples then (1 : ℝ) else 0)).trans ?_
  change (∑ z : Fin m → Fin N, (∏ i, WeightedKernel.uniformFinWeight N (z i)) *
    (if z ∈ (pairLink G x y).toPalette.tuples then (1 : ℝ) else 0)) = _
  have hweight (z : Fin m → Fin N) :
      (∏ i, WeightedKernel.uniformFinWeight N (z i)) = (1 / (N : ℝ)) ^ m := by
    simp [WeightedKernel.uniformFinWeight]
  simp_rw [hweight]
  rw [← Finset.mul_sum]
  have hcount : (∑ z : Fin m → Fin N,
      if z ∈ (pairLink G x y).toPalette.tuples then (1 : ℝ) else 0) =
        ((pairLink G x y).toPalette.tuples.card : ℝ) := by
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter (fun z : Fin m → Fin N =>
        z ∈ (pairLink G x y).toPalette.tuples)) = (pairLink G x y).toPalette.tuples := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he]
    simp
  rw [hcount, card_pairLink_toPalette_all]
  simp only [normalizedPairDegree, Nat.add_sub_cancel_right, Fintype.card_fin,
    Nat.cast_mul, div_eq_mul_inv]
  ring

end SingletonTransfer.Structure
