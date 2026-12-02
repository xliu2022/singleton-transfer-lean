module

public import SingletonTransfer.Theorems.ProductObstruction

/-!
# The ordinary obstruction as an actual uniform hypergraph

Forgetting the ordering of the symmetric rainbow product gives a finite
simple `k`-graph on exactly the same vertices. Its palette is the original
product, so the two obstruction properties transfer to actual hypergraph
homomorphisms without an additional density interface.
-/

@[expose] public section

namespace SingletonTransfer.Palette.GuardedCatalogue

universe u v w
variable {k h q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The actual finite simple uniform graph obtained from the ordinary guard
product. Isolated vertices, if any, are retained in its vertex type. -/
def ordinaryGraph (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    KGraph k (∀ i : Index A q h (q ^ 2) (MomentBounds.rationalThreshold k q) true,
      Color A q h (q ^ 2) (MomentBounds.rationalThreshold k q) true i) :=
  (product A q h (q ^ 2) (MomentBounds.rationalThreshold k q) true).toKGraph
    (product_rainbow_of_parameters A true hAedge hA hk hq hsize)

/-- Every ordering of every edge recovers exactly the ordinary product
palette, not merely a homomorphically equivalent palette. -/
@[simp] theorem ordinaryGraph_toPalette (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    (ordinaryGraph A hAedge hA hsize hk hq).toPalette =
      product A q h (q ^ 2) (MomentBounds.rationalThreshold k q) true :=
  toKGraph_toPalette _ (product_symmetric rfl)

/-- No graph homomorphism sends the ordinary obstruction to a graph whose
associated palette belongs to the root-deletion class. -/
theorem ordinaryGraph_not_hom_to_rootClass (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (H : KGraph k V)
    (hRoot : RootClass A q H.toPalette) :
    ¬ Nonempty (KGraph.Hom (ordinaryGraph A hAedge hA hsize hk hq) H) := by
  rw [← KGraph.hom_toPalette_iff, ordinaryGraph_toPalette]
  exact product_not_hom_to_rootClass A true hA hsize hk hh hq hRoot

/-- Every graph whose palette value exceeds the ordinary root-class capacity
receives a graph homomorphism from the actual ordinary obstruction. -/
theorem ordinaryGraph_hom_of_capacity_lt (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (H : KGraph k V)
    (hDense : ordinaryRootClassCapacity A q < lagrangian H.toPalette) :
    Nonempty (KGraph.Hom (ordinaryGraph A hAedge hA hsize hk hq) H) := by
  rw [← KGraph.hom_toPalette_iff, ordinaryGraph_toPalette]
  exact product_hom_of_capacity_lt A true hAedge hk hq hsize H.toPalette
    (fun _ => H.toPalette_symmetric) hDense

/-- Both obstruction properties, stated for the same concrete simple
`k`-graph and the actual hypergraph homomorphism relation. -/
theorem ordinary_graph_properties (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q) :
    let G := ordinaryGraph A hAedge hA hsize hk hq
    G.toPalette = product A q h (q ^ 2) (MomentBounds.rationalThreshold k q) true ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (H : KGraph k V),
        RootClass A q H.toPalette → ¬ Nonempty (KGraph.Hom G H)) ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (H : KGraph k V),
        ordinaryRootClassCapacity A q < lagrangian H.toPalette →
          Nonempty (KGraph.Hom G H)) := by
  refine ⟨ordinaryGraph_toPalette A hAedge hA hsize hk hq, ?_, ?_⟩
  · intro V _ _ H hRoot
    exact ordinaryGraph_not_hom_to_rootClass A hAedge hA hsize hk hh hq H hRoot
  · intro V _ _ H hDense
    exact ordinaryGraph_hom_of_capacity_lt A hAedge hA hsize hk hq H hDense

end SingletonTransfer.Palette.GuardedCatalogue
