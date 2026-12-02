module

public import SingletonTransfer.Regularity.VariablePinnedFaceCatalogueExtraction
public import SingletonTransfer.Constructions.DependentPinnedExtensionCounts

/-!
# Positive density of a preselected realization at the exact parameters

The catalogue has every bounded alphabet size, the density threshold is
real, and the auxiliary order depends on the selected catalogue member.
Different core maps have disjoint full labelled extension fibers.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open Finset TestSystem

universe u v

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000

variable {r T : ℕ} {B : Type v} [Fintype B] [DecidableEq B]

theorem exists_variable_positive_realization
    (hr : 1 ≤ r) (C : KGraph (r + 2) B) (R : Finset (Face (r + 1) B))
    (d : ℝ) {g : ℝ} (hd : 0 ≤ d) (hg : 0 < g) (hdg : d + g ≤ 1)
    (hT : r + 2 ≤ T) (n : ℕ) (hnT : T ≤ n)
    (hn : 16 * (r + 1 : ℕ) / g ≤ (n : ℝ))
    (htail : ((n : ℝ) ^ (r + 1) + R.card + 1) *
      Real.exp (-(g ^ 2 * ((n : ℝ) - (r + 1 : ℕ))) / 32) < 1 / 16)
    (hsmall : (T : ℝ) * (T.choose (r + 2) : ℝ) *
      (1 - d + ((r + 1).choose 2 : ℝ) / n) < 1)
    (H : VariableFaceCatalogue.RealMember (n := n) (T := T) C R d → ℕ)
    (type : ∀ p : VariableFaceCatalogue.RealMember (n := n) (T := T) C R d, Fin (H p) → Fin n)
    (labels : ∀ p : VariableFaceCatalogue.RealMember (n := n) (T := T) C R d,
      Finset (Fin (H p)) → FacePalette.Profile (VariableFaceCatalogue.Alphabet p.val.1)) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (Host : Type u) [Fintype Host] [DecidableEq Host], N ≤ Fintype.card Host →
        ∀ G : KGraph (r + 2) Host, ∀ tests : TestSystem (r + 2), ∀ f₀ : Fin (r + 2),
          Avoids tests f₀ → CoversOthers tests f₀ → G.TestDense tests (d + g) η →
          ∀ (A : Finset (KGraph.Embedding C G)) (a : ℝ),
            a * (Fintype.card Host : ℝ) ^ Fintype.card B ≤ A.card →
            (∀ f ∈ A, ∀ Y ∈ R, (d + g / 2) * Fintype.card Host ≤
              ((G.neighbors (Y.val.image f)).card : ℝ)) →
            ∃ p : VariableFaceCatalogue.RealMember (n := n) (T := T) C R d,
              (a * c / Fintype.card (VariableFaceCatalogue.RealMember (n := n) (T := T) C R d)) *
                (Fintype.card Host : ℝ) ^ (Fintype.card B + H p) ≤
                ((KGraph.embeddingFunctions
                  ((VariableFaceCatalogue.decode C p.val).realizationGraph (type p) (labels p)) G).card : ℝ) := by
  obtain ⟨η, c, hη, hc, N, hN, hcount⟩ := exists_variable_pinned_face_catalogue_extraction.{u, v}
    hr C R d hd hg hdg hT n hnT hn htail hsmall H type labels
  refine ⟨η, c, hη, hc, N, hN, ?_⟩
  intro Host instFin instDec hsize G tests f₀ hf₀ hcover hG A a hA hgood
  have hdegree : d * n ≤ (n : ℝ) - (r + 1 : ℕ) := by
    have hgn : 16 * (r + 1 : ℕ) ≤ (n : ℝ) * g := (div_le_iff₀ hg).mp hn
    have hmul := mul_le_mul_of_nonneg_right hdg (Nat.cast_nonneg n)
    have hr0 : (0 : ℝ) ≤ (r + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith
  let : Nonempty (VariableFaceCatalogue.RealMember (n := n) (T := T) C R d) :=
    VariableFaceCatalogue.realMember_nonempty C R d (by linarith) hnT hdegree
  let A' : Finset (B → Host) := A.image (fun f => f.toFun)
  have hcard : A'.card = A.card := card_image_of_injective _ KGraph.Embedding.toFun_injective
  have hlocal : ∀ f ∈ A',
      ∃ p : VariableFaceCatalogue.RealMember (n := n) (T := T) C R d,
        ∃ D : Finset (KGraph.Embedding
          ((VariableFaceCatalogue.decode C p.val).realizationGraph (type p) (labels p)) G),
          c * (Fintype.card Host : ℝ) ^ Fintype.card (Fin (H p)) ≤ (D.card : ℝ) ∧
            ∀ e ∈ D, ∀ b, e (Sum.inl b) = f b := by
    intro f hf
    obtain ⟨f₁, hf₁, rfl⟩ := mem_image.mp hf
    simpa only [Fintype.card_fin] using
      hcount Host hsize G tests f₀ hf₀ hcover hG f₁ (hgood f₁ hf₁)
  obtain ⟨p, hp⟩ := KGraph.exists_positive_dependent_realization
    (I := VariableFaceCatalogue.RealMember (n := n) (T := T) C R d)
    (B := B) (U := fun p => Fin (H p))
    (fun p => (VariableFaceCatalogue.decode C p.val).realizationGraph (type p) (labels p)) G A' hc.le
    (by rw [hcard]; exact hA) hlocal
  exact ⟨p, by simpa only [Fintype.card_sum, Fintype.card_fin] using hp⟩

end SingletonTransfer.Regularity
