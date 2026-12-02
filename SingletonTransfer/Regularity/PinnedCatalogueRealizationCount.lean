module

public import SingletonTransfer.Regularity.UniformFaceRealizationCoefficient
public import SingletonTransfer.Regularity.RankHostCapturedSets
public import SingletonTransfer.Palette.HigherFaceIndexRealization
public import SingletonTransfer.Palette.HigherFaceMaps
public import SingletonTransfer.Palette.CoreFaceRealizationCounting

/-! # Original-host counts for bounded catalogue realizations fixing the exact core -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition.FaceRealizationCountingParameters

open Finset RankHostGeometry

universe u v w z

attribute [local instance] Classical.propDecidable

variable {r H n : ℕ} {dmin : ℝ}
  {Host : Type v} [Fintype Host] [DecidableEq Host]
  {B : Type w} [Fintype B] [DecidableEq B]
  {C : ProperFace (r + 2) (Fin n) → Type z}

theorem count_pinned_catalogue_realization
    (E : FaceRealizationCountingParameters.{u} r H dmin)
    (S : RankHostGeometry.{u, v} r Host) (G : KGraph (r + 2) Host)
    {σ β : ℝ} {U : ℕ}
    (hU : 0 < U) (hcomplex : S.complexity ≤ U) (hdiscard : S.DiscardBudget (1 / 2))
    (hgood : S.Good (E.tests S.alphabet)
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β)
    (horder : E.cutoff S.alphabet ≤ S.order)
    (ι : Fin n ↪ S.Index) (P : CoreFacePalette (r + 1) B (Fin n) C)
    (ψ : FacePalette.AlphabetMap P.aux ((E.geometryPalette S G).restrictIndices ι))
    (f : KGraph.Embedding P.core G)
    (hpins : ∀ i b, f b ∉ S.classImage (ι i))
    (hlinks : ∀ (Y : Face (r + 1) B) i, i ∈ P.links Y →
      ∀ v ∈ S.classImage (ι i), insert v (Y.val.image f) ∈ G.edges)
    (h : ℕ) (hh : h ≤ H) (type : Fin h → Fin n)
    (labels : Finset (Fin h) → FacePalette.Profile C) :
    ∃ D : Finset (KGraph.Embedding (P.realizationGraph type labels) G),
      E.originalHostCoefficient U * (Fintype.card Host : ℝ) ^ h ≤ D.card ∧
      ∀ e ∈ D, ∀ b, e (Sum.inl b) = f b := by
  let : ∀ K : ProperFace (r + 2) S.Index, Nonempty (faceAlphabet r S.alphabet K) :=
    fun K => ⟨⟨0, S.alphabet_pos_all _⟩⟩
  let F := P.aux.realizationGraph type labels
  let newLabels (Y : Finset (Fin h)) :=
    FacePalette.indexExtendProfile ι (FacePalette.mapProfile ψ.symbol (labels Y))
  have hallow : ∀ Y ∈ F.edges,
      (E.geometryPalette S G).RealizationAllows (ι ∘ type) newLabels Y := by
    intro Y hY
    have hmap := (ψ.realizationEmbedding type labels).map_edge Y hY
    change Y.image id ∈ (((E.geometryPalette S G).restrictIndices ι).realizationGraph
      type (fun Y => FacePalette.mapProfile ψ.symbol (labels Y))).edges at hmap
    rw [image_id] at hmap
    exact ((((E.geometryPalette S G).restrictIndices ι).mem_realizationGraph _ _ Y).mp
      hmap).of_restrictIndices ι
  obtain ⟨A, hA, htypes⟩ := count_in_original_host (σ := σ) (β := β)
    E S G hU hcomplex hdiscard hgood horder h hh F (ι ∘ type) newLabels hallow
  have hclass : ∀ e ∈ A, ∀ j, e j ∈ S.classImage (ι (type j)) := by
    intro e he j
    obtain ⟨x, hx⟩ := htypes e he j
    exact (S.mem_classImage _ _).mpr ⟨x, hx.symm⟩
  obtain ⟨D, hcard, hcore, _⟩ := P.exists_fixedCoreExtension_family_of_classes
    f (fun i => S.classImage (ι i)) A hclass hpins hlinks
  exact ⟨D, hcard ▸ hA, hcore⟩

end SingletonTransfer.Regularity.ComplexPartition.FaceRealizationCountingParameters
