module

public import SingletonTransfer.Structure.NearExtremal
public import SingletonTransfer.Structure.AnchorDataCounts

/-!
# Actual hom-free cleanup from vanishing homomorphism counts

Finite recovery produces an induced data graph with few copies, rather than
an already forbidden-free graph. This module applies the proved finite-family
removal theorem to the complete bounded catalogue of homomorphic images.
The output is a spanning homomorphism-free subgraph on the actual vertex type.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter Palette
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v w z
variable {k : ℕ} {U : Type u} {V : Type v} {W : Type w}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

theorem card_homFunctions_relabel_host (Q : KGraph k U) (G : KGraph k V)
    (e : V ≃ W) :
    (homFunctions Q.toPalette (G.relabel e).toPalette).card =
      (homFunctions Q.toPalette G.toPalette).card := by
  symm
  apply Finset.card_bij (fun f _ => e ∘ f)
  · intro f hf
    let φ : Hom Q G := Hom.ofPalette ⟨f, mem_homFunctions.mp hf⟩
    exact mem_homFunctions.mpr (((G.relabelEmbedding e).toHom.comp φ).toPalette.map_tuple)
  · intro f _ g _ h
    funext x
    exact e.injective (congrFun h x)
  · intro g hg
    let φ : Hom Q (G.relabel e) := Hom.ofPalette ⟨g, mem_homFunctions.mp hg⟩
    refine ⟨e.symm ∘ g, ?_, ?_⟩
    · exact mem_homFunctions.mpr
        (((G.relabelInverseEmbedding e).toHom.comp φ).toPalette.map_tuple)
    · funext x
      exact e.apply_symm_apply (g x)

theorem card_embeddingFunctions_le_homFunctions (Q : KGraph k U) (G : KGraph k V) :
    (embeddingFunctions Q G).card ≤ (homFunctions Q.toPalette G.toPalette).card := by
  apply Finset.card_le_card
  intro f hf
  exact (mem_homFunctions_toPalette_iff Q G f).mpr (mem_embeddingFunctions.mp hf).2

omit [Fintype U] [DecidableEq U] [Fintype V] [Fintype W] in
theorem card_edges_sdiff_relabel (G B : KGraph k V) (e : V ≃ W) :
    ((G.relabel e).edges \ (B.relabel e).edges).card = (G.edges \ B.edges).card := by
  change ((G.edges.image (fun s => s.image e)) \ (B.edges.image (fun s => s.image e))).card = _
  rw [← Finset.image_sdiff _ _ (Finset.image_injective e.injective),
    Finset.card_image_of_injective _ (Finset.image_injective e.injective)]

omit [Fintype U] [DecidableEq U] [Fintype V] [Fintype W] in
theorem relabel_symm_relabel (G : KGraph k V) (e : V ≃ W) :
    (G.relabel e).relabel e.symm = G := by
  apply KGraph.ext
  simp only [relabel, Finset.image_image, Function.comp_def,
    Equiv.symm_apply_apply, Finset.image_id']

def homCountDensity (Q : KGraph k U) (G : KGraph k V) : ℝ :=
  (homFunctions Q.toPalette G.toPalette).card / (Fintype.card V : ℝ) ^ Fintype.card U

theorem homCountDensity_relabel_host (Q : KGraph k U) (G : KGraph k V) (e : V ≃ W) :
    homCountDensity Q (G.relabel e) = homCountDensity Q G := by
  simp only [homCountDensity, card_homFunctions_relabel_host, Fintype.card_congr e]

variable {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [∀ i, DecidableEq (C i)] in
/-- The quantitative removal statement on every finite host, with homomorphism
counts for the full finite catalogue, including isolated vertices. -/
theorem exists_homFree_subgraph_of_small_homCounts
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ (D : Type w) [Fintype D] [DecidableEq D], N ≤ Fintype.card D →
      ∀ G : KGraph k D,
        (∀ i : HomImageIndex F h,
          ((homFunctions (homImageFamily F h i).toPalette G.toPalette).card : ℝ) ≤
            δ * (Fintype.card D : ℝ) ^ Fintype.card (Fin i.val.1.val)) →
        ∃ B : KGraph k D, B.edges ⊆ G.edges ∧ HomFreeFamily F B ∧
          ((G.edges \ B.edges).card : ℝ) ≤ ε * (Fintype.card D : ℝ) ^ k := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    familyRemoval (homImageFamily F h) hk (homImageFamily_edges_nonempty F hF h) ε hε
  refine ⟨δ, hδ, N, ?_⟩
  intro D _ _ hn G hcounts
  let e := Fintype.equivFin D
  obtain ⟨B, hsub, hfree, hcost⟩ := hN (Fintype.card D) hn (G.relabel e) (by
    intro i
    exact (Nat.cast_le.mpr (card_embeddingFunctions_le_homFunctions
      (homImageFamily F h i) (G.relabel e))).trans (by
        simpa only [card_homFunctions_relabel_host] using hcounts i))
  refine ⟨B.relabel e.symm, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact (G.relabelInverseEmbedding e).map_edge t (hsub ht)
  · apply (homFreeFamily_iff_free_homImageFamily F hsize _).mpr
    intro i ⟨f⟩
    exact hfree i ⟨(B.relabelInverseEmbedding e.symm).comp f⟩
  · have heq := card_edges_sdiff_relabel (G.relabel e) B e.symm
    rw [relabel_symm_relabel] at heq
    simpa only [heq] using hcost

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem exists_min_homFree_subgraphOn (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (G : KGraph k W) :
    ∃ B : KGraph k W, B.edges ⊆ G.edges ∧ HomFreeFamily F B ∧
      ∀ D : KGraph k W, D.edges ⊆ G.edges → HomFreeFamily F D →
        (G.edges \ B.edges).card ≤ (G.edges \ D.edges).card := by
  let S : Finset (KGraph k W) :=
    Finset.univ.filter fun B => B.edges ⊆ G.edges ∧ HomFreeFamily F B
  have hS : S.Nonempty := by
    refine ⟨empty k W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨Finset.empty_subset _, fun i => empty_homFree (hF i)⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image S
    (fun D => (G.edges \ D.edges).card) hS
  obtain ⟨hsub, hfree⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B, hsub, hfree, ?_⟩
  intro D hD hDF
  exact hmin D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD, hDF⟩)

def homFreeCoreOn (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (G : KGraph k W) : KGraph k W :=
  Classical.choose (exists_min_homFree_subgraphOn F hF G)

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem homFreeCoreOn_spec (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (G : KGraph k W) :
    (homFreeCoreOn F hF G).edges ⊆ G.edges ∧ HomFreeFamily F (homFreeCoreOn F hF G) ∧
      ∀ D : KGraph k W, D.edges ⊆ G.edges → HomFreeFamily F D →
        (G.edges \ (homFreeCoreOn F hF G).edges).card ≤ (G.edges \ D.edges).card :=
  Classical.choose_spec (exists_min_homFree_subgraphOn F hF G)

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [∀ i, DecidableEq (C i)] in
/-- Actual minimal deletion sets tend to zero when all bounded homomorphic
image densities do. The finite vertex type may vary arbitrarily with the index. -/
theorem tendsto_homFreeCoreOn_deletion_of_homCounts
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (D : ℕ → Type w) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (G : (j : ℕ) → KGraph k (D j))
    (hn : Tendsto (fun j => Fintype.card (D j)) atTop atTop)
    (hcounts : ∀ i : HomImageIndex F h,
      Tendsto (fun j => homCountDensity (homImageFamily F h i) (G j)) atTop (nhds 0)) :
    Tendsto (fun j => ((G j).edges \ (homFreeCoreOn F hF (G j)).edges).card /
      (Fintype.card (D j) : ℝ) ^ k) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun j => ha.trans_le (by positivity))
  · intro ε hε
    obtain ⟨δ, hδ, N, hN⟩ :=
      exists_homFree_subgraph_of_small_homCounts F hk hF hsize (half_pos hε)
    have hsmall : ∀ᶠ j in atTop, ∀ i : HomImageIndex F h,
        homCountDensity (homImageFamily F h i) (G j) < δ := by
      rw [Filter.eventually_all]
      exact fun i => (hcounts i).eventually (eventually_lt_nhds hδ)
    filter_upwards [hn.eventually (eventually_ge_atTop (max N 1)), hsmall] with j hj hsmallj
    have hnpos : (0 : ℝ) < Fintype.card (D j) := Nat.cast_pos.mpr
      ((by decide : 0 < 1).trans_le ((le_max_right _ _).trans hj))
    obtain ⟨B, hsub, hfree, hcost⟩ := hN (D j) ((le_max_left _ _).trans hj) (G j) (by
      intro i
      exact ((div_lt_iff₀ (pow_pos hnpos _)).mp (hsmallj i)).le)
    have hmin := (homFreeCoreOn_spec F hF (G j)).2.2 B hsub hfree
    have hcount : (((G j).edges \ (homFreeCoreOn F hF (G j)).edges).card : ℝ) ≤
        ε / 2 * (Fintype.card (D j) : ℝ) ^ k := (Nat.cast_le.mpr hmin).trans hcost
    exact ((div_le_iff₀ (pow_pos hnpos k)).mpr hcount).trans_lt (half_lt_self hε)

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem uniformValue_sub_eq_deletionOn (G B : KGraph k W) (hsub : B.edges ⊆ G.edges) :
    G.uniformValue - B.uniformValue =
      (k.factorial : ℝ) * ((G.edges \ B.edges).card : ℝ) / (Fintype.card W : ℝ) ^ k := by
  have hc : ((G.edges \ B.edges).card : ℝ) + B.edges.card = G.edges.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  rw [G.uniformValue_eq, B.uniformValue_eq, ← hc]
  ring

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [∀ i, DecidableEq (C i)] in
theorem tendsto_uniformValue_homFreeCoreOn_of_homCounts
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (D : ℕ → Type w) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (G : (j : ℕ) → KGraph k (D j))
    (hn : Tendsto (fun j => Fintype.card (D j)) atTop atTop)
    (hcounts : ∀ i : HomImageIndex F h,
      Tendsto (fun j => homCountDensity (homImageFamily F h i) (G j)) atTop (nhds 0))
    {a : ℝ} (hp : Tendsto (fun j => (G j).uniformValue) atTop (nhds a)) :
    Tendsto (fun j => (homFreeCoreOn F hF (G j)).uniformValue) atTop (nhds a) := by
  have hd := (tendsto_homFreeCoreOn_deletion_of_homCounts F hk hF hsize D G hn hcounts).const_mul
    (k.factorial : ℝ)
  have he (j : ℕ) : (homFreeCoreOn F hF (G j)).uniformValue =
      (G j).uniformValue - (k.factorial : ℝ) *
        ((((G j).edges \ (homFreeCoreOn F hF (G j)).edges).card : ℝ) /
          (Fintype.card (D j) : ℝ) ^ k) := by
    have h := uniformValue_sub_eq_deletionOn (G j) (homFreeCoreOn F hF (G j))
      (homFreeCoreOn_spec F hF (G j)).1
    rw [mul_div_assoc] at h
    linarith only [h]
  simpa only [he, mul_zero, sub_zero] using hp.sub hd

end SingletonTransfer.KGraph
