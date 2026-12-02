module

public import SingletonTransfer.Reduced.Basic
public import SingletonTransfer.Weighted.EmpiricalSampling
public import SingletonTransfer.Regularity.ProductStepDegree

/-! Every ordered constituent completion line is tested at every actual input. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.ReducedGraph

open WeightedKernel Regularity

universe u
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I]

def CompletionDense (R : ReducedGraph 3 I) (d : ℝ) : Prop :=
  ∀ (e : Face 3 I) (i : Fin 3) (x : R.Tuple e),
    d ≤ mean (uniformFinWeight (R.size (KGraph.faceTuple e.val e.property i)))
      (fun v => indicator (R.tuples e) (Function.update x i v))

theorem CompletionDense.mono {R : ReducedGraph 3 I} {d d' : ℝ}
    (hR : R.CompletionDense d) (h : d' ≤ d) : R.CompletionDense d' :=
  fun e i x => h.trans (hR e i x)

end SingletonTransfer.ReducedGraph
