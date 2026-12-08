module

public import SingletonTransfer.Structure.ForbiddenProduct
public import SingletonTransfer.Theorems.DenseObstruction

/-!
# The actual finite obstruction in the ambient sampling argument

A dense weighted sample outside the root class supplies an injective
catalogue witness. Completing the old pairs in any target forces a genuine
homomorphism from the exact manuscript forbidden graph into that target.
The new vertices of the target need not themselves be pair covered.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph Palette

universe u v w z
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem forbiddenGraph_hom_of_dense_nonroot_pairCovered
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] (Q : KGraph k V)
    {x : V → ℝ} (hx : IsProbabilityWeight x)
    (hdense : catalogueGamma k q + (k.choose 2 : ℝ) / ((q^2 : ℕ) : ℝ) <
      weightedValue Q.toPalette x)
    (hout : ¬ RootClass (fun i => (F i).toPalette) q Q.toPalette)
    {U : Type z} [Fintype U] [DecidableEq U] (E : KGraph k U)
    (j : KGraph.Embedding Q E) (hpair : CoversPairs E.toPalette j.toHom.toPalette) :
    Nonempty (KGraph.Hom (forbiddenGraph F hF hk q hq) E) := by
  have hqk := (proposition_2_3.{u, v, w} F hF hk q hq).1
  have hm : 0 < q^2 := pow_pos (by omega) _
  have hgap : catalogueGamma k q < weightedValue Q.toPalette x -
      (k.choose 2 : ℝ) / ((q^2 : ℕ) : ℝ) := by linarith only [hdense]
  obtain ⟨S, hScard, counts, hcounts, _, hvalue⟩ :=
    exists_small_dense_subpalette_of_weighted_gap Q.toPalette Q.toPalette_rainbow hx hm hgap
  have hcert : HasDenominatorWeight (Q.toPalette.induce S) (q^2)
      (MomentBounds.rationalThreshold k q) := by
    apply (hasDenominatorWeight_iff _ _ _).mpr
    refine ⟨counts, hcounts, ?_⟩
    simpa only [MomentBounds.rationalThreshold_cast, ← catalogueGamma_eq_threshold] using hvalue
  obtain ⟨B, f, hf⟩ := exists_dense_obstruction_catalogue_of_certificate
    (fun i => (F i).toPalette) Q.toPalette Q.toPalette_rainbow
    (h := forbiddenOrder C) order_le_forbiddenOrder hout true
    (fun _ => Q.toPalette_symmetric) S hScard hcert
  have hcover : CoversPairs E.toPalette (j.toHom.toPalette.comp f) := by
    intro s t hst
    exact hpair (f s) (f t) (fun h => hst (hf h))
  obtain ⟨extension, _⟩ := CanonicalPairExtension.exists_extension_of_coversPairs
    (by omega : 2 ≤ k) (j.toHom.toPalette.comp f) hcover E.toPalette_symmetric
  obtain ⟨isoToFull⟩ := CanonicalCatalogue.hom_isoProduct_to_product
    (fun i => (F i).toPalette) q (forbiddenOrder C) (q^2)
    (MomentBounds.rationalThreshold k q) (by omega : 2 ≤ k)
  let projection : Palette.Hom
      (CanonicalCatalogue.product (fun i => (F i).toPalette) q (forbiddenOrder C) (q^2)
        (MomentBounds.rationalThreshold k q) (by omega))
      (CanonicalPairExtension.palette B.palette (by omega)) :=
    evalHom (fun D : BaseCatalogue (fun i => (F i).toPalette) q (forbiddenOrder C) (q^2)
      (MomentBounds.rationalThreshold k q) true =>
        CanonicalPairExtension.palette D.palette (by omega)) B
  have hmap := extension.comp (projection.comp isoToFull)
  have hmap' : Palette.Hom (forbiddenGraph F hF hk q hq).toPalette E.toPalette := by
    simpa only [forbiddenGraph, CanonicalCatalogue.manuscriptGraph_toPalette] using hmap
  exact ⟨KGraph.Hom.ofPalette hmap'⟩

end SingletonTransfer.Structure
