module

public import SingletonTransfer.Structure.CanonicalProductBridge

/-!
# Removing isomorphic copies from the catalogue

This is the literal `up to isomorphism` index set of the manuscript.  Choose
one base graph per isomorphism class, complete each unordered missing pair
once, and take their categorical product.  Both maps to the previously
verified product are constructed, so the density and root-class exclusion
hold for this precise representative construction as well.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 800000

namespace SingletonTransfer
namespace Palette.CanonicalCatalogue

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
variable {A : ∀ i, Palette k (C i)} {q h m : ℕ} {a : ℚ}

/-- Ordinary graph isomorphism, preserving every vertex including isolated vertices. -/
def BaseIsomorphic (B D : BaseCatalogue A q h m a true) : Prop :=
  ∃ e : Fin B.order ≃ Fin D.order,
    ∀ t : Fin k → Fin B.order, t ∈ B.palette.tuples ↔ e ∘ t ∈ D.palette.tuples

omit [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem BaseIsomorphic.refl (B : BaseCatalogue A q h m a true) : BaseIsomorphic B B :=
  ⟨Equiv.refl _, fun _ => Iff.rfl⟩

omit [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem BaseIsomorphic.symm {B D : BaseCatalogue A q h m a true}
    (hBD : BaseIsomorphic B D) : BaseIsomorphic D B := by
  obtain ⟨e, he⟩ := hBD
  refine ⟨e.symm, ?_⟩
  intro t
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using (he (e.symm ∘ t)).symm

omit [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem BaseIsomorphic.trans {B D E : BaseCatalogue A q h m a true}
    (hBD : BaseIsomorphic B D) (hDE : BaseIsomorphic D E) : BaseIsomorphic B E := by
  obtain ⟨e, he⟩ := hBD
  obtain ⟨f, hf⟩ := hDE
  exact ⟨e.trans f, fun t => (he t).trans (hf (e ∘ t))⟩

def isomorphismSetoid (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) :
    Setoid (BaseCatalogue A q h m a true) where
  r := BaseIsomorphic
  iseqv := ⟨BaseIsomorphic.refl, BaseIsomorphic.symm, BaseIsomorphic.trans⟩

abbrev IsomorphismClass (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) :=
  Quotient (isomorphismSetoid A q h m a)

instance isomorphismClassFintype (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) :
    Fintype (IsomorphismClass A q h m a) := Fintype.ofFinite _

instance isomorphismClassDecidableEq (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) :
    DecidableEq (IsomorphismClass A q h m a) := Classical.decEq _

omit [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
/-- Isomorphic bases give homomorphically equivalent unordered-pair completions. -/
theorem canonical_homs_of_base_isomorphic {B D : BaseCatalogue A q h m a true}
    (hBD : BaseIsomorphic B D) (hk : 2 ≤ k) :
    Nonempty (Hom (CanonicalPairExtension.palette B.palette hk)
      (CanonicalPairExtension.palette D.palette hk)) ∧
    Nonempty (Hom (CanonicalPairExtension.palette D.palette hk)
      (CanonicalPairExtension.palette B.palette hk)) := by
  obtain ⟨e, he⟩ := hBD
  let f : Hom B.palette D.palette := ⟨e, fun t ht => (he t).mp ht⟩
  let g : Hom D.palette B.palette := ⟨e.symm, fun t ht => by
    apply (he (e.symm ∘ t)).mpr
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using ht⟩
  exact ⟨CanonicalPairExtension.hom_of_injective_base_hom hk f e.injective,
    CanonicalPairExtension.hom_of_injective_base_hom hk g e.symm.injective⟩

abbrev IsoColor (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k)
    (c : IsomorphismClass A q h m a) := CanonicalPairExtension.Color c.out.palette hk

/-- Exactly one unordered-pair completion for each base isomorphism class. -/
def isoProduct (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    Palette k (∀ c : IsomorphismClass A q h m a, IsoColor A q h m a hk c) :=
  pi (fun c => CanonicalPairExtension.palette c.out.palette hk)

theorem hom_isoProduct_to_product (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    Nonempty (Hom (isoProduct A q h m a hk) (product A q h m a hk)) := by
  have hmaps (B : BaseCatalogue A q h m a true) :
      Nonempty (Hom (isoProduct A q h m a hk) (CanonicalPairExtension.palette B.palette hk)) := by
    let c : IsomorphismClass A q h m a := Quotient.mk _ B
    have hi : BaseIsomorphic c.out B :=
      Quotient.mk_out (s := isomorphismSetoid A q h m a) B
    obtain ⟨f⟩ := (canonical_homs_of_base_isomorphic hi hk).1
    let p : Hom (isoProduct A q h m a hk) (CanonicalPairExtension.palette c.out.palette hk) :=
      evalHom (fun d : IsomorphismClass A q h m a => CanonicalPairExtension.palette d.out.palette hk) c
    exact ⟨f.comp p⟩
  exact ⟨piHom (fun B => Classical.choice (hmaps B))⟩

theorem hom_product_to_isoProduct (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    Nonempty (Hom (product A q h m a hk) (isoProduct A q h m a hk)) := by
  exact ⟨piHom (fun c : IsomorphismClass A q h m a =>
    evalHom (fun B : BaseCatalogue A q h m a true => CanonicalPairExtension.palette B.palette hk) c.out)⟩

theorem isoProduct_homs_old (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) :
    Nonempty (Hom (isoProduct A q h m a hk) (GuardedCatalogue.product A q h m a true)) ∧
      Nonempty (Hom (GuardedCatalogue.product A q h m a true) (isoProduct A q h m a hk)) := by
  obtain ⟨f⟩ := hom_to_old_product A q h m a hk
  obtain ⟨g⟩ := old_product_hom_to A q h m a hk
  obtain ⟨f'⟩ := hom_isoProduct_to_product A q h m a hk
  obtain ⟨g'⟩ := hom_product_to_isoProduct A q h m a hk
  exact ⟨⟨f.comp f'⟩, ⟨g'.comp g⟩⟩

theorem isoProduct_symmetric (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (hk : 2 ≤ k) : (isoProduct A q h m a hk).Symmetric :=
  symmetric_pi _ (fun c => CanonicalPairExtension.symmetric c.out.palette hk)

theorem isoProduct_rainbow_of_parameters [Nonempty ι]
    (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    (isoProduct A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)).Rainbow := by
  obtain ⟨f⟩ := (isoProduct_homs_old A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)).1
  have hold := GuardedCatalogue.product_rainbow_of_parameters A true hAedge hA hk hq hsize
  intro t ht i j hij
  exact hold (f ∘ t) (f.map_tuple t ht) (congrArg f hij)

/-- The manuscript graph: one factor per isomorphism class, one guard per unordered pair. -/
def manuscriptGraph [Nonempty ι] (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    KGraph k (∀ c : IsomorphismClass A q h (q^2) (MomentBounds.rationalThreshold k q),
      IsoColor A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega) c) :=
  (isoProduct A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)).toKGraph
    (isoProduct_rainbow_of_parameters A h q hAedge hA hk hq hsize)

@[simp] theorem manuscriptGraph_toPalette [Nonempty ι]
    (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    (manuscriptGraph A h q hAedge hA hk hq hsize).toPalette =
      isoProduct A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega) :=
  toKGraph_toPalette _ (isoProduct_symmetric A q h (q^2) _ _)

theorem manuscriptGraph_homs [Nonempty ι] (A : ∀ i, Palette k (C i)) (h q : ℕ)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    Nonempty (KGraph.Hom (manuscriptGraph A h q hAedge hA hk hq hsize)
      (GuardedCatalogue.ordinaryGraph A hAedge hA hsize hk hq)) ∧
    Nonempty (KGraph.Hom (GuardedCatalogue.ordinaryGraph A hAedge hA hsize hk hq)
      (manuscriptGraph A h q hAedge hA hk hq hsize)) := by
  rw [← KGraph.hom_toPalette_iff, ← KGraph.hom_toPalette_iff,
    manuscriptGraph_toPalette, GuardedCatalogue.ordinaryGraph_toPalette]
  exact isoProduct_homs_old A q h (q^2) (MomentBounds.rationalThreshold k q) (by omega)

end Palette.CanonicalCatalogue

namespace OrdinaryTransfer

open KGraph Palette OrdinaryDensity

universe u v w
variable {k h q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Proposition 2.3(iii), for the exact product indexed up to isomorphism. -/
theorem density_manuscriptGraph_eq (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    density (fun _ : Unit => CanonicalCatalogue.manuscriptGraph (fun i => (F i).toPalette) h q
      (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize) =
        phi q k (density F) := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := CanonicalCatalogue.manuscriptGraph_homs (fun i => (F i).toPalette) h q
    (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize
  have hold := graph_edges_nonempty F hF hsize hk hq
  have hnew : (CanonicalCatalogue.manuscriptGraph (fun i => (F i).toPalette) h q
      (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize).edges.Nonempty := by
    obtain ⟨e, he⟩ := hold
    exact ⟨e.image g, g.map_edge e he⟩
  exact (density_single_eq_of_homs _ _ hnew hold f g).trans (density_graph_eq F hF hsize hk hq)

theorem manuscriptGraph_not_hom_to_rootClass (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (G : KGraph k V)
    (hRoot : RootClass (fun i => (F i).toPalette) q G.toPalette) :
    ¬ Nonempty (KGraph.Hom (CanonicalCatalogue.manuscriptGraph (fun i => (F i).toPalette) h q
      (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize) G) := by
  rintro ⟨u⟩
  obtain ⟨g⟩ := (CanonicalCatalogue.manuscriptGraph_homs (fun i => (F i).toPalette) h q
    (fun i => toPalette_tuples_nonempty (hF i)) (fun i => (F i).toPalette_rainbow) hk hq hsize).2
  exact graph_not_hom_to_rootClass F hF hsize hk hq G hRoot ⟨u.comp g⟩

end OrdinaryTransfer
end SingletonTransfer
