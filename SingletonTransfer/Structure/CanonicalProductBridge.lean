module

public import SingletonTransfer.Structure.CanonicalPairExtension
public import SingletonTransfer.Theorems.OrdinaryEffectiveTransfer

/-!
# The manuscript product and the verified ordinary transfer graph

The new factors have one fresh edge per unordered uncovered pair.  Their
product is homomorphically equivalent to the old product, which contains
all ordered-pair placement choices.  This proves that the new construction
has the same forbidden-homomorphism class and the same ordinary density.

The finite base catalogue still lists labeled representatives on `Fin n`.
Repeating an isomorphic factor is harmless by the product universal property;
no extra placement choices or reversed-pair fresh vertices remain here.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 800000

namespace SingletonTransfer

namespace Palette.CanonicalCatalogue

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

instance baseDecidableEq (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) :
    DecidableEq (BaseCatalogue A q h m a true) := Classical.decEq _

abbrev Color (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k)
    (B : BaseCatalogue A q h m a true) := CanonicalPairExtension.Color B.palette hk

def product (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    Palette k (∀ B : BaseCatalogue A q h m a true, Color A q h m a hk B) := by
  classical
  exact pi (fun B => CanonicalPairExtension.palette B.palette hk)

theorem hom_to_old_product (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    Nonempty (Hom (product A q h m a hk) (GuardedCatalogue.product A q h m a true)) := by
  classical
  have hmaps (i : GuardedCatalogue.Index A q h m a true) :
      Nonempty (Hom (product A q h m a hk) (GuardedCatalogue.extension A q h m a true i)) := by
    obtain ⟨f⟩ := CanonicalPairExtension.hom_to_ordered_guard i.1.palette hk i.2
    let p : Hom (product A q h m a hk) (CanonicalPairExtension.palette i.1.palette hk) :=
      evalHom (fun B : BaseCatalogue A q h m a true => CanonicalPairExtension.palette B.palette hk) i.1
    exact ⟨f.comp p⟩
  exact ⟨piHom (fun i => Classical.choice (hmaps i))⟩

theorem old_product_hom_to (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    Nonempty (Hom (GuardedCatalogue.product A q h m a true) (product A q h m a hk)) := by
  classical
  choose o hf using fun B : BaseCatalogue A q h m a true =>
    CanonicalPairExtension.ordered_guard_hom_to B.palette hk
  exact ⟨piHom (fun B => (Classical.choice (hf B)).comp
    (GuardedCatalogue.projection A q h m a true ⟨B, o B⟩))⟩

/-- The actual source homomorphism relation is unchanged for every target. -/
theorem hom_from_product_iff (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k)
    {W : Type w} (Q : Palette k W) :
    Nonempty (Hom (product A q h m a hk) Q) ↔
      Nonempty (Hom (GuardedCatalogue.product A q h m a true) Q) := by
  obtain ⟨f⟩ := hom_to_old_product A q h m a hk
  obtain ⟨g⟩ := old_product_hom_to A q h m a hk
  exact ⟨fun ⟨u⟩ => ⟨u.comp g⟩, fun ⟨u⟩ => ⟨u.comp f⟩⟩

theorem product_symmetric (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    (product A q h m a hk).Symmetric := by
  classical
  exact symmetric_pi _ (fun B => CanonicalPairExtension.symmetric B.palette hk)

theorem product_rainbow_of_parameters [Nonempty ι]
    (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    (product A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)).Rainbow := by
  obtain ⟨f⟩ := hom_to_old_product A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)
  have hold := GuardedCatalogue.product_rainbow_of_parameters A true hAedge hA hk hq hsize
  intro t ht i j hij
  exact hold (f ∘ t) (f.map_tuple t ht) (congrArg f hij)

/-- The single graph formed from the unordered-pair completion factors. -/
def graph [Nonempty ι] (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    KGraph k (∀ B : BaseCatalogue A q h (q^2) (MomentBounds.rationalThreshold k q) true,
      Color A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega) B) := by
  classical
  exact (product A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)).toKGraph
    (product_rainbow_of_parameters A h q hAedge hA hk hq hsize)

@[simp] theorem graph_toPalette [Nonempty ι]
    (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    (graph A h q hAedge hA hk hq hsize).toPalette =
      product A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega) := by
  classical
  exact toKGraph_toPalette _ (product_symmetric A q h (q^2) _ _)

/-- Both actual hypergraph maps bridge the new and old constructions. -/
theorem graph_homs [Nonempty ι] (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    Nonempty (KGraph.Hom (graph A h q hAedge hA hk hq hsize)
      (GuardedCatalogue.ordinaryGraph A hAedge hA hsize hk hq)) ∧
    Nonempty (KGraph.Hom (GuardedCatalogue.ordinaryGraph A hAedge hA hsize hk hq)
      (graph A h q hAedge hA hk hq hsize)) := by
  constructor
  · rw [← KGraph.hom_toPalette_iff, graph_toPalette, GuardedCatalogue.ordinaryGraph_toPalette]
    exact hom_to_old_product A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)
  · rw [← KGraph.hom_toPalette_iff, graph_toPalette, GuardedCatalogue.ordinaryGraph_toPalette]
    exact old_product_hom_to A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)

theorem graph_edges_nonempty [Nonempty ι] (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    (graph A h q hAedge hA hk hq hsize).edges.Nonempty := by
  obtain ⟨g⟩ := (graph_homs A h q hAedge hA hk hq hsize).2
  obtain ⟨e, he⟩ := GuardedCatalogue.ordinaryGraph_edges_nonempty A hAedge hA hsize hk hh hq
  exact ⟨e.image g, g.map_edge e he⟩

end Palette.CanonicalCatalogue

namespace OrdinaryDensity

theorem density_single_eq_of_homs {k : ℕ} {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : KGraph k V) (H : KGraph k W) (hG : G.edges.Nonempty) (hH : H.edges.Nonempty)
    (f : KGraph.Hom G H) (g : KGraph.Hom H G) :
    density (fun _ : Unit => G) = density (fun _ : Unit => H) := by
  rw [density_eq_ordinaryDeficientCapacity _ (fun _ => hG),
    density_eq_ordinaryDeficientCapacity _ (fun _ => hH)]
  unfold Palette.ordinaryDeficientCapacity
  congr 1
  funext P
  apply propext
  constructor
  · rintro ⟨hfree, hR, hS⟩
    refine ⟨?_, hR, hS⟩
    intro _ ⟨u⟩
    exact hfree () ⟨u.comp f.toPalette⟩
  · rintro ⟨hfree, hR, hS⟩
    refine ⟨?_, hR, hS⟩
    intro _ ⟨u⟩
    exact hfree () ⟨u.comp g.toPalette⟩

end OrdinaryDensity

namespace OrdinaryTransfer

open KGraph Palette OrdinaryDensity

universe u v w
variable {k h q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The transfer formula for the actual unordered-pair completion product. -/
theorem density_canonicalGraph_eq (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q) :
    density (fun _ : Unit => CanonicalCatalogue.graph (fun i => (F i).toPalette) h q
      (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize) =
        phi q k (density F) := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := CanonicalCatalogue.graph_homs (fun i => (F i).toPalette) h q
    (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize
  have heq := density_single_eq_of_homs _ _
    (CanonicalCatalogue.graph_edges_nonempty _ h q _ _ hk hh hq hsize)
    (graph_edges_nonempty F hF hsize hk hq) f g
  exact heq.trans (density_graph_eq F hF hsize hk hq)

/-- The same graph admits no map into any literal root-class member. -/
theorem canonicalGraph_not_hom_to_rootClass (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V)
    (hRoot : RootClass (fun i => (F i).toPalette) q G.toPalette) :
    ¬ Nonempty (KGraph.Hom (CanonicalCatalogue.graph (fun i => (F i).toPalette) h q
      (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize) G) := by
  rintro ⟨u⟩
  obtain ⟨g⟩ := (CanonicalCatalogue.graph_homs (fun i => (F i).toPalette) h q
    (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize).2
  exact graph_not_hom_to_rootClass F hF hsize hk hq G hRoot ⟨u.comp g⟩

end OrdinaryTransfer
end SingletonTransfer
