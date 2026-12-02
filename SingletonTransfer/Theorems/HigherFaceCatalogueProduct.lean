module

public import SingletonTransfer.Theorems.HigherFaceUniversalProduct
public import SingletonTransfer.Palette.HigherFaceCloneCatalogue
public import SingletonTransfer.Palette.HigherFaceCatalogueScalars
public import SingletonTransfer.Density.FaceCatalogueUpper
public import SingletonTransfer.Density.TestProductUpper
public import SingletonTransfer.Density.JoinCapacityLower

/-! # One fixed finite product realizes every one-free-coordinate rational density -/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open Finset KGraph TestDensity FaceCatalogue Palette CoreAxis

attribute [local instance] Classical.propDecidable

theorem exists_higher_face_singleton_of_family
    (m q h l : ℕ) (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a)))
    (hF : ∀ a, (F a).edges.Nonempty)
    (hh : 1 ≤ h) (hkh : m + 3 ≤ h) (horder : ∀ a, orders a ≤ h)
    (hq : higherFaceSelectorBound (m + 3) h ≤ q)
    (A : FiniteEdgeFamily (m + 3))
    (houtside : ∀ i, ¬ Nonempty (KGraph.JoinPartition F (A.graph i) (Fin q)))
    (hidentity : ∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
      density A.graph S = psi q (density F S)) :
    ∃ v : ℕ, ∃ G : KGraph (m + 3) (Fin v), G.edges.Nonempty ∧
      ¬ Nonempty (KGraph.JoinPartition F G (Fin q)) ∧
      ∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
        density (fun _ : Unit => G) S = psi q (density F S) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (Fin A.size) := ⟨⟨0, A.size_pos⟩⟩
  obtain ⟨scalars, _, hkT, hclique, hc⟩ := higher_face_selector_scalars hh hkh hq
  have hqpos : 1 ≤ q :=
    (Nat.one_le_iff_ne_zero.mpr (by positivity : 2 ^ 100 * h ^ 8 ≠ 0)).trans
      ((le_max_left _ _).trans hq)
  let d := higherFaceCatalogueLevel q
  obtain ⟨g, hg, hd, hdg, hbase⟩ := higherFaceCatalogue_margin q hqpos
  let C := cloneCore A q
  let R := cloneFaces A q hc
  have hC : ∀ i, (C i).edges.Nonempty := cloneCore_has_edge A q
  have hR := cloneFaces_linear A q hc
  have hCR := cloneCore_meets_faces A q hc
  obtain ⟨Nselector, hNselector, hproduct⟩ :=
    exists_higher_face_universal_product_order m q h hh hkh hq
  obtain ⟨Nupper, _, hupper⟩ := exists_catalogue_order_for_density_upper
    (r := m + 1) (by omega) C R hC hR hCR d hd hg hdg hkT
  obtain ⟨n, hn, hnlarge, hTn, hcomplete, hsample⟩ :=
    exists_higher_face_catalogue_order (m + 3) (shadowSelectorLength h)
      (max Nselector Nupper) scalars.deficit_pos hclique
  have hsmall : (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose (m + 3) : ℝ) *
      (1 - (d : ℝ) + ((m + 2).choose 2 : ℝ) / n) < 1 := by
    have hk : m + 3 - 1 = m + 2 := by omega
    simpa only [d, higherFaceCatalogueLevel_cast, sub_sub_cancel, hk] using hsample
  have hdRat : d ≤ 1 := by exact_mod_cast (show (d : ℝ) ≤ 1 by linarith)
  have hcomplete' : (d : ℝ) * n ≤ (n : ℝ) - (m + 2 : ℕ) := by
    have hk : m + 3 - 1 = m + 2 := by omega
    simpa only [d, higherFaceCatalogueLevel_cast, hk] using hcomplete
  let Catalog := Family (n := n) (T := shadowSelectorLength h) C R d
  let : Nonempty Catalog := family_nonempty C R d hdRat hTn hcomplete'
  obtain ⟨t, ht, σ, hσ⟩ := exists_repeated_ordinal Catalog
  let : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  let : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  let P (j : Fin t) := decode (C (σ j).1) (σ j).2.val
  let core (j : Fin t) : KGraph.Embedding
      ((A.graph (σ j).1).blowup (LinearChromatic.witnessOrder (m + 2) (q.choose 2)))
      (P j).core := KGraph.Embedding.refl _
  have hdegree : ∀ j, (P j).aux.support.HasMinCodegree
      ((1 - directedGuardDeficit q) * n) := by
    intro j
    simpa only [d, higherFaceCatalogueLevel_cast] using (σ j).2.property.1
  have hcliques : ∀ j, (P j).aux.UniformCliqueMarginals (shadowSelectorLength h) :=
    fun j => (σ j).2.property.2.1
  have hlinks : ∀ j v E (hE : E ∈
      (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc).edges),
      (1 - directedGuardDeficit q) * n ≤ ((P j).links
        (Face.map (coreCloneMap (core j) v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc).uniform E hE⟩)).card := by
    intro j v E hE
    have hmem := KGraph.cloneFace_mem_cloneConstraintFaces
      (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc) v
      ⟨E, (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc).uniform E hE⟩ hE
    have h := (σ j).2.property.2.2.1 _ hmem
    have heq : coreCloneMap (core j) v = KGraph.cloneClass v := by
      ext a <;> rfl
    rw [heq]
    simpa only [d, higherFaceCatalogueLevel_cast] using h
  obtain ⟨H, type, labels, hprodOutside⟩ := hproduct n
    ((Nat.le_max_left _ _).trans hnlarge) t inferInstance inferInstance
    (fun _ => CloneVertex A q) (Alphabet (m + 2) n (shadowSelectorLength h)) P
    l inferInstance orders F (fun _ => Fin A.order) (fun j => A.graph (σ j).1) core
    hdegree hcliques horder hlinks (fun j => houtside (σ j).1)
  let RF := realizationFamily C R d (fun _ : Catalog => type) (fun _ : Catalog => labels)
  have hRF : ∀ p : Catalog, (RF p).edges.Nonempty :=
    realizationFamily_edges_nonempty C R d _ _ hC
  let G := KGraph.pi (fun j : Fin t => RF (σ j))
  have hGedge : G.edges.Nonempty := pi_edges_nonempty _ (fun j => hRF (σ j))
  have hGout : ¬ Nonempty (KGraph.JoinPartition F G (Fin q)) := hprodOutside
  have hden : ∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
      density (fun _ : Unit => G) S = psi q (density F S) := by
    intro S hS
    have hCden : density C S = psi q (density F S) := by
      rw [show C = fun i => (A.graph i).blowup
        (LinearChromatic.witnessOrder (m + 2) (q.choose 2)) by rfl,
        density_blowup_eq A.graph (by omega) A.has_edge _ (LinearChromatic.witnessOrder_pos _ _),
        hidentity S hS]
    have hbaseline : (d : ℝ) + g ≤ density C S := by
      rw [hCden]
      exact hbase.trans (psi_mono q (density_nonneg hF S) (density_le_one hF S))
    have hRFupper := hupper n ((Nat.le_max_right _ _).trans hnlarge) hsmall H
      (fun _ => type) (fun _ => labels) S hS hbaseline
    apply le_antisymm
    · calc
        density (fun _ : Unit => G) S ≤ density (fun j : Fin t => RF (σ j)) S :=
          density_pi_le_family _ (by omega) (fun j => hRF (σ j)) S
        _ = density RF S := density_reindex_eq RF σ hσ S
        _ ≤ density C S := hRFupper
        _ = psi q (density F S) := hCden
    · exact JoinDensity.psi_le_density_of_outside hF q S (by omega)
        (by simpa only [show m + 3 - 1 = m + 2 by omega] using hS) G hGout
  let e := Fintype.equivFin (Fin t → CloneVertex A q ⊕ Fin H)
  refine ⟨Fintype.card (Fin t → CloneVertex A q ⊕ Fin H), G.relabel e,
    hGedge.image _, ?_, ?_⟩
  · rintro ⟨J⟩
    exact hGout ⟨J.comap (G.relabelEmbedding e)⟩
  · intro S hS
    rw [density_relabel_source_eq (fun _ : Unit => G) (fun _ => e)]
    exact hden S hS

end SingletonTransfer
