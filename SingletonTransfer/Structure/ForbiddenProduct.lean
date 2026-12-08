module

public import SingletonTransfer.Structure.CanonicalIsomorphismCatalogue
public import SingletonTransfer.Hypergraph.Relabel
public import SingletonTransfer.Weighted.GuardGap

/-! # Proposition 2.3 with the manuscript's parameters and exact graph -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open scoped BigOperators
open KGraph Palette OrdinaryDensity

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The largest forbidden order, retaining isolated vertices. -/
def forbiddenOrder (C : ι → Type v) [∀ i, Fintype (C i)] : ℕ :=
  Finset.univ.sup (fun i => Fintype.card (C i))

omit [Nonempty ι] [∀ i, DecidableEq (C i)] in
theorem order_le_forbiddenOrder (i : ι) : Fintype.card (C i) ≤ forbiddenOrder C :=
  Finset.le_sup (f := fun i => Fintype.card (C i)) (Finset.mem_univ i)

omit [∀ i, DecidableEq (C i)] in
theorem arity_le_forbiddenOrder (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) : k ≤ forbiddenOrder C := by
  let i : ι := Classical.choice inferInstance
  obtain ⟨e, he⟩ := hF i
  exact ((F i).uniform e he).symm.le.trans
    ((Finset.card_le_univ e).trans (order_le_forbiddenOrder i))

/-- The unchanged threshold, computed only with natural-number arithmetic. -/
def forbiddenThreshold (k : ℕ) (C : ι → Type v) [∀ i, Fintype (C i)] : ℕ :=
  SelectorParameters.computedQ k (forbiddenOrder C)

omit [Nonempty ι] [∀ i, DecidableEq (C i)] in
theorem forbiddenThreshold_eq_original :
    forbiddenThreshold k C = SelectorParameters.Q k (forbiddenOrder C) :=
  SelectorParameters.computedQ_eq k _

omit [∀ i, DecidableEq (C i)] in
theorem effectiveThreshold_eq_forbiddenThreshold (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    OrdinaryTransfer.computedThreshold k C = forbiddenThreshold k C := by
  unfold OrdinaryTransfer.computedThreshold forbiddenThreshold
  rw [show Finset.univ.sup (fun i => Fintype.card (C i)) = forbiddenOrder C by rfl,
    max_eq_right (arity_le_forbiddenOrder F hF)]

/-- Exactly the rational threshold gamma in the manuscript. -/
def catalogueGamma (k q : ℕ) : ℝ :=
  1 - (k.choose 2 : ℝ) / (q : ℝ) +
    (3 * (k : ℝ) * ((k.choose 3 : ℝ) + (k.choose 4 : ℝ)) + 1) / (q : ℝ)^2

theorem catalogueGamma_eq_threshold (k q : ℕ) :
    catalogueGamma k q = MomentBounds.threshold k (q : ℝ) := rfl

/-- The graph used in Proposition 2.3, using one representative of each isomorphism class. -/
def forbiddenGraph (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :=
  CanonicalCatalogue.manuscriptGraph (fun i => (F i).toPalette) (forbiddenOrder C) q
    (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow)
    hk (by rwa [← forbiddenThreshold_eq_original]) order_le_forbiddenOrder

omit [Nonempty ι] in
/-- Part (i), stated for the actual induced finite hypergraph. -/
theorem exists_small_root_obstruction (F : ∀ i, KGraph k (C i)) (q : ℕ)
    {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V)
    (hout : ¬ RootClass (fun i => (F i).toPalette) q G.toPalette) :
    ∃ B : Finset V, B.card ≤ forbiddenOrder C *
      ∑ j ∈ Finset.range (q+1), (forbiddenOrder C)^j ∧
      ¬ RootClass (fun i => (F i).toPalette) q (G.induce B).toPalette := by
  obtain ⟨B, hBcard, hBout⟩ := exists_bounded_induced_obstruction (fun i => (F i).toPalette)
    G.toPalette G.toPalette_rainbow order_le_forbiddenOrder hout
  exact ⟨B, hBcard, by simpa only [KGraph.induce, KGraph.toPalette_clone, Palette.induce] using hBout⟩

omit [Nonempty ι] [∀ i, DecidableEq (C i)] in
/-- Part (ii), with the sampling denominator `m = q^2`. -/
theorem catalogue_gap (hk : 3 ≤ k) {q : ℕ} (hq : forbiddenThreshold k C ≤ q) :
    (k.choose 2 : ℝ) / ((q^2 : ℕ) : ℝ) < phi q k 0 - catalogueGamma k q := by
  have hQ : SelectorParameters.Q k (forbiddenOrder C) ≤ q := by
    rwa [← forbiddenThreshold_eq_original]
  simpa only [Nat.cast_pow, catalogueGamma_eq_threshold] using SelectorParameters.guard_gap hk hQ

/-- The obstruction also excludes non-rainbow root palettes, allowing whole root classes to collapse. -/
theorem forbiddenGraph_palette_not_hom_to_rootClass (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (P : Palette k V)
    (hRoot : RootClass (fun i => (F i).toPalette) q P) :
    ¬ Nonempty (Palette.Hom (forbiddenGraph F hF hk q hq).toPalette P) := by
  rintro ⟨f⟩
  have hQ : SelectorParameters.Q k (forbiddenOrder C) ≤ q := by
    rwa [← forbiddenThreshold_eq_original]
  obtain ⟨g⟩ := (CanonicalCatalogue.manuscriptGraph_homs (fun i => (F i).toPalette)
    (forbiddenOrder C) q (fun i => toPalette_tuples_nonempty (hF i))
    (fun i => (F i).toPalette_rainbow) hk hQ order_le_forbiddenOrder).2
  have hcomp := f.comp g.toPalette
  rw [GuardedCatalogue.ordinaryGraph_toPalette] at hcomp
  exact GuardedCatalogue.product_not_hom_to_rootClass (fun i => (F i).toPalette) true
    (fun i => (F i).toPalette_rainbow) order_le_forbiddenOrder hk
    (arity_le_forbiddenOrder F hF) hQ hRoot ⟨hcomp⟩

/-- Parts (i)--(iii), the curvature threshold, and the exact computable parameter choice. -/
theorem proposition_2_3 (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :
    let h := forbiddenOrder C
    let m := q^2
    let N0 := h * ∑ j ∈ Finset.range (q+1), h^j
    let γ := catalogueGamma k q
    let H := forbiddenGraph F hF hk q hq
    k ≤ q ∧ (k-1)*(k-2) < q ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V),
        ¬ RootClass (fun i => (F i).toPalette) q G.toPalette →
        ∃ B : Finset V, B.card ≤ N0 ∧
          ¬ RootClass (fun i => (F i).toPalette) q (G.induce B).toPalette) ∧
      (k.choose 2 : ℝ) / (m : ℝ) < phi q k 0 - γ ∧
      H.edges.Nonempty ∧ density (fun _ : Unit => H) = phi q k (density F) ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V),
        RootClass (fun i => (F i).toPalette) q G.toPalette → ¬ Nonempty (KGraph.Hom H G)) := by
  have hQ : SelectorParameters.Q k (forbiddenOrder C) ≤ q := by
    rwa [← forbiddenThreshold_eq_original]
  have hdeg : (k-1)*(k-2)+1 ≤ q := by
    exact_mod_cast (SelectorParameters.bounds hQ).degree
  have hmul : k-1 ≤ (k-1)*(k-2) := by
    simpa using Nat.mul_le_mul_left (k-1) (show 1 ≤ k-2 by omega)
  refine ⟨by omega, by omega, ?_, catalogue_gap hk hq, ?_, ?_, ?_⟩
  · intro V _ _ G hout
    exact exists_small_root_obstruction F q G hout
  · obtain ⟨g⟩ := (CanonicalCatalogue.manuscriptGraph_homs (fun i => (F i).toPalette)
      (forbiddenOrder C) q (fun i => toPalette_tuples_nonempty (hF i))
      (fun i => (F i).toPalette_rainbow) hk hQ order_le_forbiddenOrder).2
    obtain ⟨e, he⟩ := OrdinaryTransfer.graph_edges_nonempty F hF order_le_forbiddenOrder hk hQ
    exact ⟨e.image g, g.map_edge e he⟩
  · exact OrdinaryTransfer.density_manuscriptGraph_eq F hF order_le_forbiddenOrder hk hQ
  · intro V _ _ G hRoot
    exact OrdinaryTransfer.manuscriptGraph_not_hom_to_rootClass F hF order_le_forbiddenOrder hk hQ G hRoot

end SingletonTransfer.Structure
