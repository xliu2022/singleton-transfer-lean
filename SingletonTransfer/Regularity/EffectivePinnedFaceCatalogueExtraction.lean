module

public import SingletonTransfer.Regularity.EffectivePinnedCountingSample
public import SingletonTransfer.Regularity.PinnedCatalogueRealizationCount
public import SingletonTransfer.Palette.BoundedFaceCatalogueExtraction

/-!
# Quantitative extraction of a prescribed bounded realization over an exact core

The finite palette catalogue and one realization for each catalogue entry
are fixed before all regularity and host parameters. Every actual good core
has a positive, uniformly bounded number of extensions to one of those
same prescribed realizations, with the original core map fixed pointwise.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open Finset ComplexPartition RankHostGeometry Reduced.Sampling TestSystem

universe u v

attribute [local instance] Classical.propDecidable

variable {r T : ℕ} {B : Type v} [Fintype B] [DecidableEq B]

theorem pinnedFaceSampleBound_extraction
    (hr : 1 ≤ r) (C : KGraph (r + 2) B) (R : Finset (Face (r + 1) B))
    (d g : ℚ) (hd : 0 ≤ (d : ℝ)) (hg : 0 < (g : ℝ)) (hdg : (d : ℝ) + (g : ℝ) ≤ 1)
    (hT : r + 2 ≤ T) :
    ∀ n : ℕ, pinnedFaceSampleBound r R.card g ≤ n →
      (T : ℝ) * (T.choose (r + 2) : ℝ) *
        (1 - (d : ℝ) + ((r + 1).choose 2 : ℝ) / n) < 1 →
      ∀ H : ℕ,
        ∀ type : FaceCatalogue.Member (n := n) (T := T) C R d → Fin H → Fin n,
        ∀ labels : ∀ _p : FaceCatalogue.Member (n := n) (T := T) C R d,
          Finset (Fin H) → FacePalette.Profile (FaceCatalogue.Alphabet (r + 1) n T),
          ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∃ N : ℕ, 0 < N ∧
            ∀ (Host : Type u) [Fintype Host] [DecidableEq Host],
              N ≤ Fintype.card Host → ∀ G : KGraph (r + 2) Host,
                ∀ tests : TestSystem (r + 2), ∀ f₀ : Fin (r + 2),
                  Avoids tests f₀ → CoversOthers tests f₀ → G.TestDense tests ((d : ℝ) + (g : ℝ)) η →
                  ∀ f : KGraph.Embedding C G,
                    (∀ Y ∈ R, ((d : ℝ) + (g : ℝ) / 2) * Fintype.card Host ≤
                      ((G.neighbors (Y.val.image f)).card : ℝ)) →
                    ∃ p : FaceCatalogue.Member (n := n) (T := T) C R d,
                      ∃ D : Finset (KGraph.Embedding
                        ((FaceCatalogue.decode C p.val).realizationGraph (type p) (labels p)) G),
                        c * (Fintype.card Host : ℝ) ^ H ≤ D.card ∧
                        ∀ e ∈ D, ∀ b, e (Sum.inl b) = f b := by
  have hsample := pinnedFaceSampleBound_spec.{u, v} r hr R g hd hg hdg
  intro n hn hsmall H type labels
  have hnM : pinnedFaceSampleBound r (Fintype.card R) g ≤ n := by
    simpa only [Fintype.card_coe] using hn
  have hnpos : 0 < n := lt_of_lt_of_le (by
    unfold pinnedFaceSampleBound
    omega) hnM
  let : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  obtain ⟨E⟩ := nonempty_faceRealizationCountingParameters.{u} r H
    (show 0 < (g : ℝ) / 64 by positivity)
  obtain ⟨U, hU, η, hη, N, hN, hrun⟩ := hsample n hnM H (Fintype.card B) E
  refine ⟨η, E.originalHostCoefficient U, hη, E.originalHostCoefficient_pos hU, N, hN, ?_⟩
  intro Host instHostFintype instHostDecEq hsize G tests f₀ hf₀ hcover hG f hneighbors
  let sets (Y : R) : Finset Host := G.neighbors (Y.val.val.image f)
  let pins : Finset Host := univ.image f
  have hpins : pins.card ≤ Fintype.card B := by
    exact (card_image_le).trans (le_of_eq (card_univ))
  obtain ⟨S, ι, hcomplex, hgood, horder, hcapture, havoid, hdiscard, hdegree, hset⟩ :=
    hrun Host hsize G tests f₀ hf₀ hcover hG sets
      (fun Y => hneighbors Y.val Y.property) pins hpins
  let Q := (E.geometryPalette S G).restrictIndices ι
  let instFace : ∀ J : ProperFace (r + 2) (Fin n),
      Nonempty (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) ι J) :=
    fun J => ⟨⟨0, S.alphabet_pos_all _⟩⟩
  let links (Y : Face (r + 1) B) : Finset (Fin n) :=
    if Y ∈ R then univ.filter (fun i => ι i ∈ S.capturedClasses (G.neighbors (Y.val.image f)))
    else ∅
  have hdegree₀ : Q.HasMinAverageCodegree
      (fun J => uniformWeight (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) ι J)) (d : ℝ) := by
    intro W hW
    exact (by linarith : (d : ℝ) ≤ (d : ℝ) + (g : ℝ) / 8).trans (hdegree W hW)
  have hcliques : Q.UniformCliqueMarginals T := by
    apply Q.uniformCliqueMarginals_of_averageCodegree (by omega) hT
      (fun J => uniformWeight (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) ι J))
      (fun _ => isProbabilityWeight_uniformWeight) (r := 1 - (d : ℝ)) (by linarith)
    · simpa only [sub_sub_cancel] using hdegree₀
    · have hrank : r + 2 - 1 = r + 1 := by omega
      simpa only [Fintype.card_fin, hrank] using hsmall
  have hlinksize : ∀ Y ∈ R, (d : ℝ) * n ≤ ((links Y).card : ℝ) := by
    intro Y hY
    have h := hset ⟨Y, hY⟩
    change ((d : ℝ) + (g : ℝ) / 8) * n ≤
      ((univ.filter fun v : Fin n =>
        ι v ∈ S.capturedClasses (G.neighbors (Y.val.image f))).card : ℝ) at h
    dsimp only [links]
    rw [ite_eq_left hY]
    exact (mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ (d : ℝ) + (g : ℝ) / 8)
      (Nat.cast_nonneg _)).trans h
  obtain ⟨p, ⟨ψ⟩, hplinks⟩ := FaceCatalogue.exists_bounded_catalogue_representation
    C R d Q links hnpos hT hdegree₀ hcliques hlinksize
      (fun Y hY => by simp only [links, ite_eq_right hY])
  have hpinned : ∀ i b, f b ∉ S.classImage (ι i) := by
    intro i b hb
    obtain ⟨x, hx⟩ := (S.mem_classImage _ _).mp hb
    exact havoid (ι i) x (mem_image.mpr ⟨b, mem_univ _, hx.symm⟩)
  have hmixed : ∀ (Y : Face (r + 1) B) i,
      i ∈ (FaceCatalogue.decode C p.val).links Y →
        ∀ v ∈ S.classImage (ι i), insert v (Y.val.image f) ∈ G.edges := by
    intro Y i hi v hv
    rw [hplinks] at hi
    by_cases hY : Y ∈ R
    · dsimp only [links] at hi
      rw [ite_eq_left hY, mem_filter] at hi
      obtain ⟨x, rfl⟩ := (S.mem_classImage _ _).mp hv
      exact KGraph.mem_neighbors.mp ((S.mem_capturedClasses _ _).mp hi.2 x)
    · simp only [links, ite_eq_right hY, Finset.notMem_empty] at hi
  obtain ⟨D, hcount, hcore⟩ := E.count_pinned_catalogue_realization
    (σ := (g : ℝ) / 64) (β := 1 / 2) S G hU hcomplex hdiscard hgood horder
    ι (FaceCatalogue.decode C p.val) ψ f hpinned hmixed H (le_refl _) (type p) (labels p)
  exact ⟨p, D, hcount, hcore⟩

end SingletonTransfer.Regularity
