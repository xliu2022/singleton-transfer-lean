module

public import SingletonTransfer.Regularity.RankHostFacePaletteDensity
public import SingletonTransfer.Density.CofaceAndSetSampling
public import SingletonTransfer.Palette.HigherFaceIndexRestriction

/-! # Actual dense face palettes sampled from a pinned original-host geometry -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open Finset ComplexPartition TestSystem SamplingProbability FacePrefixAveraging
open Reduced.Sampling
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]
  {J : Type w} [Fintype J]

theorem exists_sampled_original_face_palette
    (S : RankHostGeometry.{u, v} r Host) (G : KGraph (r + 2) Host)
    {tests : TestSystem (r + 2)} {d η ρ κ σ τ γsrc ν ε θ γ a ζ : ℝ}
    (hG : G.TestDense tests d η) (f : Fin (r + 2))
    (hf : Avoids tests f) (hc : CoversOthers tests f)
    (q n : ℕ) (sets : J → Finset Host)
    (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hτ : 0 ≤ τ)
    (hbalance : BalancedProfiles S.hierarchy σ)
    (hsource : S.SourceSuccess (OriginalHost.edgeColour G) q γsrc ν)
    (hν : 0 ≤ ν) (hγε : γsrc ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hregularity : γsrc + θ + θ / ε ≤ ε)
    (hρ : S.DiscardBudget ρ) (hρd : ρ ≤ d)
    (herror : η * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      κ * Fintype.card S.Index * (S.order : ℝ) ^ (r + 2))
    (hγ : 0 < γ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hζ : 0 < ζ) (hζone : ζ ≤ 1)
    (hmargin : a ≤ d - ρ - κ - (r + 1 : ℕ) / (Fintype.card S.Index : ℝ) - σ - τ - (1 + σ) * γ)
    (hsets : ∀ j, S.CapturesSet (sets j))
    (hsetsize : ∀ j, (a + ρ) * Fintype.card Host ≤ ((sets j).card : ℝ))
    (hkn : r + 2 ≤ n) (hn : 4 * ((r + 1 : ℕ) + 1 : ℝ) / ζ ≤ n)
    (hbudget : (n : ℝ) ^ 2 / Fintype.card S.Index +
      ((Fintype.card J : ℝ) + 1) * (n : ℝ) ^ (r + 1) *
        ((ν / (θ * (1 - σ))) / γ + Real.exp (-ζ ^ 2 * (n : ℝ) / 2)) < 1) :
    ∃ g : Fin n ↪ S.Index,
      ((S.originalFacePalette G q ε τ).restrictIndices g).HasMinAverageCodegree
        (fun K => uniformWeight (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) g K)) (a - ζ) ∧
      ∀ j, (a - ζ) * n ≤
        ((univ.filter fun v : Fin n => g v ∈ S.capturedClasses (sets j)).card : ℝ) := by
  let : Nonempty S.Index := Fintype.card_pos_iff.mp S.index_pos
  let P := S.originalFacePalette G q ε τ
  let w : Finset S.Index → ℝ := P.setProbability
    (fun K => uniformWeight (faceAlphabet r S.alphabet K))
  let b := S.sourceBadProfileFraction G q ε
  have hw : ∀ X, w X ∈ Set.Icc (0 : ℝ) 1 := S.originalFacePalette_probability_mem G q ε τ
  have hb : ∀ E, 0 ≤ b E := S.sourceBadProfileFraction_nonneg G q ε
  have hβ : 0 ≤ ν / (θ * (1 - σ)) := div_nonneg hν (mul_pos hθ (sub_pos.mpr hσ)).le
  have hbad := S.sourceBadProfileFraction_total G q hsource hbalance hσ hγε hε hθ hregularity
  have hgood : ∀ x : OtherPositions f → S.Index, Function.Injective x → prefixMean b f x ≤ γ →
      a ≤ finiteMean (fun v => w (insert v (KGraph.prefixEdge f x))) := by
    intro x hx hbx
    have h := S.originalHost_prefix_weight_mean_lower G hG f hf hc hρ hρd herror
      w (fun X => (hw X).1) b hσ0 hτ
      (fun E => S.originalFacePalette_density_loss G q ε τ hσ0 hσ hτ hbalance E) x hx
    have hbmul := mul_le_mul_of_nonneg_left hbx (by linarith : 0 ≤ (1 : ℝ) + σ)
    linarith
  have hsetclass (j : J) : a * Fintype.card S.Index ≤ ((S.capturedClasses (sets j)).card : ℝ) := by
    have h := S.capturedClasses_density_lower (sets j) (hsets j) hρ
      (show ρ ≤ a + ρ by linarith) (hsetsize j)
    simpa only [add_sub_cancel_right] using h
  have hr : r + 2 - 1 = r + 1 := by omega
  obtain ⟨g, hcoface, hset⟩ := exists_coface_and_set_sample f w hw b hb
    (fun j => S.capturedClasses (sets j)) n ha1 hζ hζone hβ hγ hkn
    (by simpa only [hr] using hn) hbad hgood hsetclass
    (by simpa only [hr] using hbudget)
  refine ⟨g, ?_, hset⟩
  let : ∀ K : ProperFace (r + 2) (Fin n),
      Nonempty (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) g K) :=
    fun K => ⟨⟨0, S.alphabet_pos_all _⟩⟩
  intro U hU
  have h := hcoface U hU
  have hsum : (∑ v ∈ univ \ U,
      (P.restrictIndices g).setProbability
        (fun K => uniformWeight (FacePalette.indexAlphabet (faceAlphabet r S.alphabet) g K))
        (insert v U)) = ∑ v ∈ univ \ U, w (insert (g v) (U.image g)) := by
    apply sum_congr rfl
    intro v _
    exact P.restrictIndices_cofaceProbability_uniform g U v
  rw [← hsum] at h
  rw [FacePalette.averageCodegree_eq_sum_local _ _
    (fun _ => isProbabilityWeight_uniformWeight) U hU, Fintype.card_fin]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < n by omega))).mpr h

end SingletonTransfer.Regularity.RankHostGeometry
