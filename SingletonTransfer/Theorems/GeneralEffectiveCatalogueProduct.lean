module

public import SingletonTransfer.Palette.GeneralFaceCatalogueComputation
public import SingletonTransfer.Theorems.GeneralFaceCatalogueProduct
public import SingletonTransfer.Density.EffectiveFaceCatalogueUpper
public import SingletonTransfer.Density.EffectiveDirectedCatalogueUpper

/-!
# A terminating search for the actual singleton product

The search enumerates finite labels and tests the exact finite catalogue
product. Its acceptance predicate uses rational arithmetic and finite
embedding tests. The selector proves termination; the effective extraction
bound proves that every accepted output has all the required densities.
-/

@[expose] public section

namespace SingletonTransfer

open Finset KGraph TestDensity FaceCatalogue Palette CoreAxis

namespace GeneralSingletonSearch

def gap (q : ℕ) : ℚ :=
  DirectedGuardCatalogue.rationalGuardSampleLevel q - higherFaceCatalogueLevel q

theorem gap_spec (q : ℕ) (hq : 1 ≤ q) :
    0 < (gap q : ℝ) ∧ 0 ≤ (higherFaceCatalogueLevel q : ℝ) ∧
      (higherFaceCatalogueLevel q : ℝ) + (gap q : ℝ) ≤ 1 ∧
      (higherFaceCatalogueLevel q : ℝ) + (gap q : ℝ) ≤ psi q 0 := by
  obtain ⟨hd, hgap, htop, hbase⟩ := directedGuardMargin q hq
  simp only [gap, Rat.cast_sub, DirectedGuardCatalogue.rationalGuardSampleLevel_cast,
    higherFaceCatalogueLevel_cast]
  exact ⟨sub_pos.mpr hgap, hd, by linarith, by linarith⟩

abbrev Data (s T : ℕ) :=
  Σ n : ℕ, Σ H : ℕ, (Fin H → Fin n) ×
    (Finset (Fin H) → FacePalette.Profile (Alphabet s n T))

instance (s T : ℕ) : Encodable (Data s T) := by
  unfold Data
  infer_instance

def sampleBound {m : ℕ} (A : FiniteEdgeFamily (m + 3)) (q : ℕ)
    (hc : 1 ≤ q.choose 2) : ℕ :=
  familySampleBound (m + 1) (cloneFaces A q hc) (gap q)

def Valid {m l : ℕ} (q h : ℕ) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a)))
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (w : Data (m + 2) (shadowSelectorLength h)) : Prop :=
  0 < w.1 ∧ sampleBound A q hc ≤ w.1 ∧ shadowSelectorLength h ≤ w.1 ∧
    higherFaceCatalogueLevel q * (w.1 : ℚ) ≤ (w.1 : ℚ) - (m + 2 : ℕ) ∧
    (shadowSelectorLength h : ℚ) * ((shadowSelectorLength h).choose (m + 3) : ℚ) *
      (1 - higherFaceCatalogueLevel q + ((m + 2).choose 2 : ℚ) / w.1) < 1 ∧
    ¬ finiteJoinPartitionTest F
      (computedRealizationProduct (cloneCore A q) (cloneFaces A q hc)
        (higherFaceCatalogueLevel q) w.2.1 w.2.2.1 w.2.2.2) (Fin q)

instance {m l : ℕ} (q h : ℕ) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a)))
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (w : Data (m + 2) (shadowSelectorLength h)) : Decidable (Valid q h orders F A hc w) := by
  unfold Valid
  infer_instance

theorem exists_valid {m l q h : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a)))
    (hh : 1 ≤ h) (hkh : m + 3 ≤ h) (horder : ∀ a, orders a ≤ h)
    (hq : generalFaceSelectorBound (m + 3) h ≤ q)
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (houtside : ∀ i, ¬ Nonempty (JoinPartition F (A.graph i) (Fin q))) :
    ∃ w, Valid q h orders F A hc w := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (Fin A.size) := ⟨⟨0, A.size_pos⟩⟩
  obtain ⟨scalars, _, _, hclique, _⟩ := general_face_selector_scalars (by omega) hkh hq
  have hqpos : 1 ≤ q := by
    by_contra hnot
    have he : q = 0 := by omega
    subst q
    norm_num at hc
  obtain ⟨hg, hd, hdg, _⟩ := gap_spec q hqpos
  let d := higherFaceCatalogueLevel q
  let C := cloneCore A q
  let R := cloneFaces A q hc
  obtain ⟨N, _, hproduct⟩ := exists_general_face_universal_product_order m q h hh hkh hq
  obtain ⟨n, hn, hnlarge, hTn, hcomplete, hsample⟩ :=
    exists_higher_face_catalogue_order (m + 3) (shadowSelectorLength h)
      (max N (sampleBound A q hc)) scalars.deficit_pos hclique
  have hsmall : (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose (m + 3) : ℝ) *
      (1 - (d : ℝ) + ((m + 2).choose 2 : ℝ) / n) < 1 := by
    have hk : m + 3 - 1 = m + 2 := by omega
    simpa only [d, higherFaceCatalogueLevel_cast, sub_sub_cancel, hk] using hsample
  have hdRat : d ≤ 1 := by exact_mod_cast (show (d : ℝ) ≤ 1 by linarith)
  have hcomplete' : (d : ℝ) * n ≤ (n : ℝ) - (m + 2 : ℕ) := by
    have hk : m + 3 - 1 = m + 2 := by omega
    simpa only [d, higherFaceCatalogueLevel_cast, hk] using hcomplete
  let t := computedFamilyOrder (n := n) (T := shadowSelectorLength h) C R d
  let σ := computedFamilyIndex (n := n) (T := shadowSelectorLength h) C R d
  have ht : 2 ≤ t := computedFamilyOrder_two_le C R d hdRat hTn hcomplete'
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
    have hmemdegree := (σ j).2.property.2.2.1 _ hmem
    have heq : coreCloneMap (core j) v = KGraph.cloneClass v := by
      ext a <;> rfl
    rw [heq]
    simpa only [d, higherFaceCatalogueLevel_cast] using hmemdegree
  obtain ⟨H, type, labels, hprod⟩ := hproduct n
    ((Nat.le_max_left _ _).trans hnlarge) t inferInstance inferInstance
    (fun _ => CloneVertex A q) (Alphabet (m + 2) n (shadowSelectorLength h)) P
    l inferInstance orders F (fun _ => Fin A.order) (fun j => A.graph (σ j).1) core
    hdegree hcliques horder hlinks (fun j => houtside (σ j).1)
  refine ⟨⟨n, H, type, labels⟩, hn, (Nat.le_max_right _ _).trans hnlarge, hTn,
    ?_, ?_, ?_⟩
  · exact_mod_cast hcomplete'
  · change (shadowSelectorLength h : ℚ) * ((shadowSelectorLength h).choose (m + 3) : ℚ) *
      (1 - d + ((m + 2).choose 2 : ℚ) / n) < 1
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hsmall
  · rw [finiteJoinPartitionTest_iff, computedRealizationProduct_eq_pi]
    exact hprod

/-- Natural-number enumeration with a proved successful stopping point. -/
def data {m l q h : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a)))
    (hh : 1 ≤ h) (hkh : m + 3 ≤ h) (horder : ∀ a, orders a ≤ h)
    (hq : generalFaceSelectorBound (m + 3) h ≤ q)
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (houtside : ∀ i, ¬ Nonempty (JoinPartition F (A.graph i) (Fin q))) :
    Data (m + 2) (shadowSelectorLength h) :=
  Encodable.choose (exists_valid hl orders F hh hkh horder hq A hc houtside)

theorem data_spec {m l q h : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a)))
    (hh : 1 ≤ h) (hkh : m + 3 ≤ h) (horder : ∀ a, orders a ≤ h)
    (hq : generalFaceSelectorBound (m + 3) h ≤ q)
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (houtside : ∀ i, ¬ Nonempty (JoinPartition F (A.graph i) (Fin q))) :
    Valid q h orders F A hc (data hl orders F hh hkh horder hq A hc houtside) :=
  Encodable.choose_spec (exists_valid hl orders F hh hkh horder hq A hc houtside)

theorem valid_product_spec {m l q h : ℕ} (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a))) (hF : ∀ a, (F a).edges.Nonempty)
    (hkT : m + 3 ≤ shadowSelectorLength h)
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (hidentity : ∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
      density A.graph S = psi q (density F S))
    (w : Data (m + 2) (shadowSelectorLength h)) (hw : Valid q h orders F A hc w) :
    let G := computedRealizationProduct (cloneCore A q) (cloneFaces A q hc)
      (higherFaceCatalogueLevel q) w.2.1 w.2.2.1 w.2.2.2
    G.edges.Nonempty ∧ ¬ Nonempty (JoinPartition F G (Fin q)) ∧
      ∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
        density (fun _ : Unit => G) S = psi q (density F S) := by
  classical
  rcases w with ⟨n, H, type, labels⟩
  rcases hw with ⟨_, hN, hTn, hcomplete, hsmall, hout⟩
  let : Nonempty (Fin A.size) := ⟨⟨0, A.size_pos⟩⟩
  have hqpos : 1 ≤ q := by
    by_contra hnot
    have he : q = 0 := by omega
    subst q
    norm_num at hc
  obtain ⟨hg, hd, hdg, hbase⟩ := gap_spec q hqpos
  let d := higherFaceCatalogueLevel q
  let C := cloneCore A q
  let R := cloneFaces A q hc
  have hC : ∀ i, (C i).edges.Nonempty := cloneCore_has_edge A q
  have hR := cloneFaces_linear A q hc
  have hCR := cloneCore_meets_faces A q hc
  have hdRat : d ≤ 1 := by exact_mod_cast (show (d : ℝ) ≤ 1 by linarith)
  have hcomplete' : (d : ℝ) * n ≤ (n : ℝ) - (m + 2 : ℕ) := by
    exact_mod_cast hcomplete
  have hsmall' : (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose (m + 3) : ℝ) *
      (1 - (d : ℝ) + ((m + 2).choose 2 : ℝ) / n) < 1 := by
    have hs := (Rat.cast_lt (K := ℝ)).mpr hsmall
    push_cast at hs
    exact hs
  let t := computedFamilyOrder (n := n) (T := shadowSelectorLength h) C R d
  let σ := computedFamilyIndex (n := n) (T := shadowSelectorLength h) C R d
  have hσ := computedFamilyIndex_surjective (n := n) (T := shadowSelectorLength h) C R d
  have ht : 2 ≤ t := computedFamilyOrder_two_le C R d hdRat hTn hcomplete'
  let : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  let Catalog := Family (n := n) (T := shadowSelectorLength h) C R d
  let RF := realizationFamily C R d (fun _ : Catalog => type) (fun _ : Catalog => labels)
  have hRF : ∀ p : Catalog, (RF p).edges.Nonempty :=
    realizationFamily_edges_nonempty C R d _ _ hC
  let G := computedRealizationProduct C R d H type labels
  have hGpi : G = KGraph.pi (fun j : Fin t => RF (σ j)) :=
    computedRealizationProduct_eq_pi C R d H type labels
  have hGedge : G.edges.Nonempty := by
    rw [hGpi]
    exact pi_edges_nonempty _ (fun j => hRF (σ j))
  have hGout : ¬ Nonempty (JoinPartition F G (Fin q)) := by
    exact fun hJ => hout ((finiteJoinPartitionTest_iff F G).mpr hJ)
  refine ⟨hGedge, hGout, ?_⟩
  intro S hS
  have hCden : density C S = psi q (density F S) := by
    rw [show C = fun i => (A.graph i).blowup
      (LinearChromatic.witnessOrder (m + 2) (q.choose 2)) by rfl,
      density_blowup_eq A.graph (by omega) A.has_edge _ (LinearChromatic.witnessOrder_pos _ _),
      hidentity S hS]
  have hbaseline : (d : ℝ) + (gap q : ℝ) ≤ density C S := by
    rw [hCden]
    exact hbase.trans (psi_mono q (density_nonneg hF S) (density_le_one hF S))
  have hRFupper := familySampleBound_density_upper
    (r := m + 1) (by omega) C R hC hR hCR d (gap q) hd hg hdg hkT
    n hN hsmall' H (fun _ => type) (fun _ => labels) S hS hbaseline
  apply le_antisymm
  · calc
      density (fun _ : Unit => G) S ≤ density (fun j : Fin t => RF (σ j)) S := by
        rw [hGpi]
        exact density_pi_le_family _ (by omega) (fun j => hRF (σ j)) S
      _ = density RF S := density_reindex_eq RF σ hσ S
      _ ≤ density C S := hRFupper
      _ = psi q (density F S) := hCden
  · exact JoinDensity.psi_le_density_of_outside hF q S (by omega)
      (by simpa only [show m + 3 - 1 = m + 2 by omega] using hS) G hGout

def graph {m l q h : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a)))
    (hh : 1 ≤ h) (hkh : m + 3 ≤ h) (horder : ∀ a, orders a ≤ h)
    (hq : generalFaceSelectorBound (m + 3) h ≤ q)
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (houtside : ∀ i, ¬ Nonempty (JoinPartition F (A.graph i) (Fin q))) :
    Σ v : ℕ, KGraph (m + 3) (Fin v) :=
  let w := data hl orders F hh hkh horder hq A hc houtside
  ⟨computedRealizationOrder (n := w.1) (T := shadowSelectorLength h)
    (cloneCore A q) (cloneFaces A q hc) (higherFaceCatalogueLevel q) w.2.1,
   computedRealizationGraph (cloneCore A q) (cloneFaces A q hc)
    (higherFaceCatalogueLevel q) w.2.1 w.2.2.1 w.2.2.2⟩

theorem graph_spec {m l q h : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a))) (hF : ∀ a, (F a).edges.Nonempty)
    (hh : 1 ≤ h) (hkh : m + 3 ≤ h) (horder : ∀ a, orders a ≤ h)
    (hq : generalFaceSelectorBound (m + 3) h ≤ q)
    (A : FiniteEdgeFamily (m + 3)) (hc : 1 ≤ q.choose 2)
    (houtside : ∀ i, ¬ Nonempty (JoinPartition F (A.graph i) (Fin q)))
    (hidentity : ∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
      density A.graph S = psi q (density F S)) :
    let G := (graph hl orders F hh hkh horder hq A hc houtside).2
    G.edges.Nonempty ∧ ¬ Nonempty (JoinPartition F G (Fin q)) ∧
      ∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
        density (fun _ : Unit => G) S = psi q (density F S) := by
  classical
  obtain ⟨_, _, hkT, _, _⟩ := general_face_selector_scalars (by omega) hkh hq
  let w := data hl orders F hh hkh horder hq A hc houtside
  have hw := data_spec hl orders F hh hkh horder hq A hc houtside
  obtain ⟨hG, hout, hden⟩ := valid_product_spec orders F hF hkT A hc hidentity w hw
  let G := computedRealizationProduct (cloneCore A q) (cloneFaces A q hc)
    (higherFaceCatalogueLevel q) w.2.1 w.2.2.1 w.2.2.2
  let e := MixedTree.encodedEquivFin
    (Fin (computedFamilyOrder (n := w.1) (T := shadowSelectorLength h)
      (cloneCore A q) (cloneFaces A q hc) (higherFaceCatalogueLevel q)) → CloneVertex A q ⊕ Fin w.2.1)
  change (G.relabel e).edges.Nonempty ∧
    ¬ Nonempty (JoinPartition F (G.relabel e) (Fin q)) ∧ _
  refine ⟨hG.image _, ?_, ?_⟩
  · rintro ⟨J⟩
    exact hout ⟨J.comap (G.relabelEmbedding e)⟩
  · intro S hS
    change density (fun _ : Unit => G.relabel e) S = psi q (density F S)
    rw [density_relabel_source_eq (fun _ : Unit => G) (fun _ => e)]
    exact hden S hS

end GeneralSingletonSearch

end SingletonTransfer
