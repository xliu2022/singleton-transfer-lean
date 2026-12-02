module

public import SingletonTransfer.Theorems.OrdinaryTransfer
public import SingletonTransfer.Weighted.SelectorParametersComputable

/-!
# Effective ordinary transfer from the finite input family

The threshold uses the manuscript's choice of the maximum forbidden order,
and its natural-number computation equals the original formula exactly.
Both the threshold and the resulting graph depend only on finite input data.
-/

@[expose] public section

namespace SingletonTransfer.OrdinaryTransfer

open KGraph Palette OrdinaryDensity

universe u v w
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

omit [Nonempty ι] [∀ i, DecidableEq (C i)] in
/-- The original threshold, computed entirely in natural-number arithmetic
from the arity and the orders of the forbidden vertex types. -/
def computedThreshold (k : ℕ) (C : ι → Type v) [∀ i, Fintype (C i)] : ℕ :=
  SelectorParameters.computedQ k
    (max k (Finset.univ.sup (fun i => Fintype.card (C i))))

omit [Nonempty ι] [∀ i, DecidableEq (C i)] in
theorem computedThreshold_eq (k : ℕ) (C : ι → Type v) [∀ i, Fintype (C i)] :
    computedThreshold k C =
      SelectorParameters.Q k (max k (Finset.univ.sup (fun i => Fintype.card (C i)))) :=
  SelectorParameters.computedQ_eq k _

/-- The actual finite output graph, with its size bound supplied directly
by the finite forbidden family. All proof arguments are erased by evaluation. -/
def effectiveGraph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k C ≤ q) :=
  graph (q := q) F hF
    (fun i => (Finset.le_sup (f := fun i => Fintype.card (C i))
      (Finset.mem_univ i)).trans (le_max_right k _))
    hk (by simpa only [computedThreshold_eq] using hq)

theorem effectiveGraph_edges_nonempty (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k C ≤ q) :
    (effectiveGraph F hF hk q hq).edges.Nonempty :=
  graph_edges_nonempty F hF _ hk _

/-- Ordinary polynomial transfer with an executable threshold calculated
from the input family; there is no externally supplied size or density bound. -/
theorem density_effectiveGraph_eq (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k C ≤ q) :
    density (fun _ : Unit => effectiveGraph F hF hk q hq) =
      phi q k (density F) :=
  density_graph_eq F hF _ hk _

theorem tendsto_extremalNumber_effectiveGraph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k C ≤ q) :
    Filter.Tendsto
      (fun n : ℕ =>
        (extremalNumber (fun _ : Unit => effectiveGraph F hF hk q hq) n : ℝ) / n.choose k)
      Filter.atTop (nhds (phi q k (density F))) :=
  tendsto_extremalNumber_graph F hF _ hk _

/-- The effective ordinary branch, including the literal root-class
obstruction for the same graph returned by the finite construction. -/
theorem effective_ordinary_transfer (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k C ≤ q) :
    let H := effectiveGraph F hF hk q hq
    H.edges.Nonempty ∧ density (fun _ : Unit => H) = phi q k (density F) ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V),
        RootClass (fun i => (F i).toPalette) q G.toPalette →
          ¬ Nonempty (Hom H G)) :=
  ordinary_transfer F hF _ hk _

end SingletonTransfer.OrdinaryTransfer
