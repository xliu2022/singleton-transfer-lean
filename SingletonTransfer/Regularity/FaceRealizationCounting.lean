module

public import SingletonTransfer.Regularity.FaceRealizationRegularity
public import SingletonTransfer.Regularity.StrongTypedCounting
public import SingletonTransfer.Regularity.ShadowFaces

/-!
# Proportional actual counts of prescribed face realizations

The top tolerance precedes every hierarchy alphabet. A source graph may
use a repeated type map and independent labels on distinct actual faces.
The allowed palette cells supply all original top edges; strong counting
then gives a positive proportion of distinct injective original embeddings.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J] [LinearOrder J]

def faceRealizationCopyCoefficient {k : ℕ} (F : KGraph k J)
    (a : ℕ → ℕ) (dmin : ℝ) : ℝ :=
  (1 / 4 : ℝ) * dmin ^ F.edges.card *
    ∏ Y ∈ lowerShadow F, (a Y.card : ℝ)⁻¹

omit [LinearOrder J] in
theorem faceRealizationCopyCoefficient_pos {k : ℕ} (F : KGraph k J)
    (a : ℕ → ℕ) (ha : ∀ j, 0 < j → j < k → 0 < a j)
    {dmin : ℝ} (hdmin : 0 < dmin) :
    0 < faceRealizationCopyCoefficient F a dmin := by
  unfold faceRealizationCopyCoefficient
  exact mul_pos (mul_pos (by norm_num) (pow_pos hdmin _))
    (Finset.prod_pos fun Y hY => inv_pos.mpr (Nat.cast_pos.mpr
      (ha Y.card (lowerShadow_positive F Y hY) (lowerShadow_rank F Y hY))))

theorem exists_top_tolerance_for_faceRealization_counting
    (r : ℕ) (F : KGraph (r + 2) J) {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℕ → ℕ), a 1 = 1 →
      (∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type v) [Fintype I] [LinearOrder I] (V : I → Type w)
            [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (P : Labeling V (r + 1) a) (G : KGraph (r + 2) (Sigma V)),
              RegularCells P (fun _ => 1) (fun _ => η) →
              (∀ p : Profile I (r + 1) a, (fiber P p).Nonempty) →
              ∀ (τ : J → I)
                (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a)),
                (∀ E ∈ F.edges,
                  (hierarchyFacePalette P G Q ε dmin).RealizationAllows τ labels E) →
                ∃ E : Finset (KGraph.Embedding F G),
                  faceRealizationCopyCoefficient F a dmin *
                    (n : ℝ) ^ Fintype.card J ≤ E.card ∧
                  ∀ f ∈ E, ∀ j, (f j).fst = τ j := by
  obtain ⟨ε, hε, hstrong⟩ := exists_top_tolerance_for_strong_typed_counting
    F (lowerShadow F) (by omega) (lowerShadow_positive F)
    (lowerShadow_downClosed F) (lowerShadow_rank F)
    (fun _ hX _ hYX hY hcard => proper_mem_lowerShadow F hX hYX hY hcard) hdmin
  refine ⟨ε, hε, ?_⟩
  intro a ha1 ha
  have hapos (j : ℕ) (hj : 0 < j) (hjr : j < r + 2) : 0 < a j := by
    by_cases hj1 : j = 1
    · simpa only [hj1, ha1] using Nat.zero_lt_one
    · exact ha j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hd (Y : Finset J) (hY : Y ∈ lowerShadow F) :
      (a Y.card : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := by
    have h := hapos Y.card (lowerShadow_positive F Y hY) (lowerShadow_rank F Y hY)
    exact ⟨inv_pos.mpr (Nat.cast_pos.mpr h),
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr h)⟩
  obtain ⟨η, hη, Q, hQ, N, hN, hcount⟩ := hstrong (fun Y => (a Y.card : ℝ)⁻¹) hd
  refine ⟨η, hη, Q, hQ, N, hN, ?_⟩
  intro n hn I instIndex instOrder V instVertex instNonempty instSigma hsize
    P G hreg hfull τ labels hallow
  let R := faceRealizationRelations P ha1 G τ labels
  let dtop := fun Y => relativeDensity (R Y) (lowerDomain R Y)
  have htop (Y : Finset J) (hY : Y ∈ F.edges) :=
    faceRealizationRelations_top_regular P ha1 G Q ε dmin τ labels (hallow Y hY)
  have hlow (Y : Finset J) (hY : Y ∈ lowerShadow F) :
      RegularOn (R Y) (lowerDomain R Y)
        (FaceTest 1 (⟨Y, rfl⟩ : Face Y.card J)) ((a Y.card : ℝ)⁻¹) η := by
    obtain ⟨hYpos, hYrank, E, hE, hYE⟩ := (mem_lowerShadow F Y).mp hY
    have hEallow := hallow E hE
    have hτ := RealizationAllows.injOn_type hEallow
    obtain ⟨_, p, _, hp⟩ := hEallow
    exact faceRealizationRelations_lower_regular P ha1 G τ labels hη hreg hfull
      hτ hYE hp hYpos hYrank
  have h := hcount n hn I V hsize τ R G dtop
    (fun Y hY => (htop Y hY).1) hlow (fun Y hY => (htop Y hY).2)
    (fun Y hY _ hx => faceRealizationRelations_host P ha1 G τ labels (F.uniform Y hY) hx)
  exact h.2

end SingletonTransfer.Regularity.ComplexPartition
