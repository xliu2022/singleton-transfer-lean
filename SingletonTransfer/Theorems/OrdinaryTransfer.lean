module

public import SingletonTransfer.Density.OrdinaryUpper
public import SingletonTransfer.Density.OrdinaryExtremal
public import SingletonTransfer.Theorems.OrdinaryObstructionCapacity

/-!
# The ordinary polynomial transfer theorem

The finite guard product is an actual simple uniform hypergraph. The
ordinary density interface identifies its forbidden-homomorphism capacity
with its usual Turán density, completing the ordinary branch of the paper's
polynomial transformation with the original parameter bound `Q k h`.
-/

@[expose] public section

namespace SingletonTransfer.OrdinaryTransfer

open KGraph Palette OrdinaryDensity

universe u v w
variable {k h q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The computable ordinary guard product, taking actual forbidden graphs
as input and retaining the original product vertex type. -/
def graph (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :=
  GuardedCatalogue.ordinaryGraph (fun i => (F i).toPalette)
    (fun i => toPalette_tuples_nonempty (hF i))
    (fun i => (F i).toPalette_rainbow) hsize hk hq

omit [Fintype ι] [∀ i, DecidableEq (C i)] in
private theorem arity_le_bound (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) : k ≤ h := by
  let i : ι := Classical.choice inferInstance
  obtain ⟨e, he⟩ := hF i
  calc
    k = e.card := ((F i).uniform e he).symm
    _ ≤ Fintype.card (C i) := Finset.card_le_univ e
    _ ≤ h := hsize i

theorem graph_edges_nonempty (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    (graph F hF hsize hk hq).edges.Nonempty :=
  GuardedCatalogue.ordinaryGraph_edges_nonempty (fun i => (F i).toPalette)
    (fun i => toPalette_tuples_nonempty (hF i))
    (fun i => (F i).toPalette_rainbow) hsize hk (arity_le_bound F hF hsize) hq

/-- The ordinary branch of the polynomial transfer theorem, for the
specified concrete output graph and the standard ordinary density. -/
theorem density_graph_eq (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    density (fun _ : Unit => graph F hF hsize hk hq) =
      phi q k (density F) := by
  rw [density_eq_ordinaryDeficientCapacity _
    (fun _ => graph_edges_nonempty F hF hsize hk hq)]
  change ordinaryDeficientCapacity
    (fun _ : Unit => (GuardedCatalogue.ordinaryGraph (fun i => (F i).toPalette)
      (fun i => toPalette_tuples_nonempty (hF i))
      (fun i => (F i).toPalette_rainbow) hsize hk hq).toPalette) = _
  rw [GuardedCatalogue.ordinaryGraph_ordinaryDeficientCapacity_eq
    (fun i => (F i).toPalette) (fun i => toPalette_tuples_nonempty (hF i))
    (fun i => (F i).toPalette_rainbow) hsize hk (arity_le_bound F hF hsize) hq]
  rw [ordinaryRootClassCapacity_eq_phi (fun i => (F i).toPalette) q
    (SelectorParameters.q_pos hk hq) (by omega)
    (fun i => toPalette_tuples_nonempty (hF i))]
  rw [density_eq_ordinaryDeficientCapacity F hF]

/-- The concrete output avoids every target in the literal root-deletion
class, using actual hypergraph homomorphisms. -/
theorem graph_not_hom_to_rootClass (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V)
    (hRoot : RootClass (fun i => (F i).toPalette) q G.toPalette) :
    ¬ Nonempty (Hom (graph F hF hsize hk hq) G) :=
  GuardedCatalogue.ordinaryGraph_not_hom_to_rootClass (fun i => (F i).toPalette)
    (fun i => toPalette_tuples_nonempty (hF i))
    (fun i => (F i).toPalette_rainbow) hsize hk (arity_le_bound F hF hsize) hq G hRoot

/-- The same ordinary transfer formula in the standard extremal-number
limit, with binomial normalization and no auxiliary analytic assumptions. -/
theorem tendsto_extremalNumber_graph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    Filter.Tendsto
      (fun n : ℕ =>
        (extremalNumber (fun _ : Unit => graph F hF hsize hk hq) n : ℝ) / n.choose k)
      Filter.atTop (nhds (phi q k (density F))) := by
  rw [← density_graph_eq F hF hsize hk hq]
  exact tendsto_extremalNumber_div_choose
    (fun _ => graph_edges_nonempty F hF hsize hk hq)

/-- Density and structural obstruction for the same actual finite graph. -/
theorem ordinary_transfer (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    let H := graph F hF hsize hk hq
    H.edges.Nonempty ∧ density (fun _ : Unit => H) = phi q k (density F) ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V),
        RootClass (fun i => (F i).toPalette) q G.toPalette →
          ¬ Nonempty (Hom H G)) := by
  refine ⟨graph_edges_nonempty F hF hsize hk hq,
    density_graph_eq F hF hsize hk hq, ?_⟩
  intro V _ _ G hRoot
  exact graph_not_hom_to_rootClass F hF hsize hk hq G hRoot

end SingletonTransfer.OrdinaryTransfer
