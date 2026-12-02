module

public import SingletonTransfer.Density.CodegreeSampling
public import SingletonTransfer.Density.ExtremalNumber
public import SingletonTransfer.Theorems.DirectCodegree

/-!
# The usual codegree limit and Theorem 4.25

The finite sampling theorem identifies the threshold with the limit of the
integer extremal codegree numbers. No sampling hypothesis remains in the
results exported from this module.
-/

@[expose] public section

namespace SingletonTransfer.CodegreeDensity

universe u
variable {V : Type u} [DecidableEq V]

/-- The usual normalized integer extremal codegree sequence converges to `density F`. -/
theorem tendsto_extremalNumber_div {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    Filter.Tendsto (fun n : ℕ => (extremalNumber F n : ℝ) / n)
      Filter.atTop (nhds (density F)) :=
  tendsto_extremalNumber_div_of_sampling CodegreeSampling.sampling_statement hF

/-- The finite normalized real extremal formulation has the same limit. -/
theorem tendsto_finiteDensity {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    Filter.Tendsto (finiteDensity F) Filter.atTop (nhds (density F)) :=
  tendsto_finiteDensity_of_sampling CodegreeSampling.sampling_statement hF

end SingletonTransfer.CodegreeDensity

namespace SingletonTransfer.Direct

open CodegreeDensity

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Theorem 4.25 written directly as a limit of the usual extremal numbers. -/
theorem direct_codegree_limit (F : ThreeGraph V) (q : ℕ) (hF : F.edges.Nonempty) :
    Filter.Tendsto (fun n : ℕ => (extremalNumber (graph F q) n : ℝ) / n)
      Filter.atTop (nhds (psi q (density F))) := by
  have h := tendsto_extremalNumber_div (graph_edges_nonempty F q hF)
  rwa [density_direct_eq F q hF] at h

end SingletonTransfer.Direct
