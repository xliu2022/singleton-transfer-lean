module

public import SingletonTransfer.Regularity.FaceRealizationParameters
public import SingletonTransfer.Regularity.RankHostGeometryConfiguration
public import SingletonTransfer.Regularity.RankOriginalHostErrorBudget

/-! # Original-host realization coefficients uniform over all bounded geometries -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition.FaceRealizationCountingParameters

open RankHostGeometry

universe u v

attribute [local instance] Classical.propDecidable

variable {r H : ℕ} {dmin : ℝ}

def coefficientEnvelope (E : FaceRealizationCountingParameters.{u} r H dmin) (U : ℕ) : ℝ :=
  lowerErrorEnvelope (fun z : Fin (r + 2) → ℕ =>
    E.coefficient (configurationAlphabet r z)) U

theorem coefficientEnvelope_pos (E : FaceRealizationCountingParameters.{u} r H dmin)
    (U : ℕ) : 0 < E.coefficientEnvelope U :=
  lowerErrorEnvelope_pos _ (fun _z => E.coefficient_pos _) U

theorem coefficientEnvelope_le (E : FaceRealizationCountingParameters.{u} r H dmin)
    {Host : Type v} (S : RankHostGeometry.{u, v} r Host) {U : ℕ}
    (hU : S.complexity ≤ U) : E.coefficientEnvelope U ≤ E.coefficient S.alphabet := by
  have h := lowerErrorEnvelope_le
    (fun z : Fin (r + 2) → ℕ => E.coefficient (configurationAlphabet r z))
    S.configuration (S.configuration_le_of_complexity_le hU)
  simpa only [coefficientEnvelope, configurationAlphabet_configuration] using h

def originalHostCoefficient (E : FaceRealizationCountingParameters.{u} r H dmin)
    (U : ℕ) : ℝ := E.coefficientEnvelope U / (2 * U : ℝ) ^ H

theorem originalHostCoefficient_pos (E : FaceRealizationCountingParameters.{u} r H dmin)
    {U : ℕ} (hU : 0 < U) : 0 < E.originalHostCoefficient U :=
  div_pos (E.coefficientEnvelope_pos U) (pow_pos (by positivity) _)

theorem originalHostCoefficient_count_le
    (E : FaceRealizationCountingParameters.{u} r H dmin)
    {Host : Type v} [Fintype Host] (S : RankHostGeometry.{u, v} r Host) {U h : ℕ}
    (hU : 0 < U) (hcomplex : S.complexity ≤ U) (hdiscard : S.DiscardBudget (1 / 2))
    (hh : h ≤ H) :
    E.originalHostCoefficient U * (Fintype.card Host : ℝ) ^ h ≤
      E.coefficient S.alphabet * (S.order : ℝ) ^ h := by
  have hratio := S.host_card_le_twice_complexity_order hcomplex hdiscard
  have hbase : (1 : ℝ) ≤ 2 * U := by exact_mod_cast (by omega : 1 ≤ 2 * U)
  have hpow : (Fintype.card Host : ℝ) ^ h ≤ (2 * U : ℝ) ^ H * (S.order : ℝ) ^ h := by
    calc
      _ ≤ (2 * U * S.order : ℝ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hratio h
      _ = (2 * U : ℝ) ^ h * (S.order : ℝ) ^ h := mul_pow _ _ _
      _ ≤ (2 * U : ℝ) ^ H * (S.order : ℝ) ^ h :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hh) (by positivity)
  calc
    _ ≤ E.originalHostCoefficient U * ((2 * U : ℝ) ^ H * (S.order : ℝ) ^ h) :=
      mul_le_mul_of_nonneg_left hpow (E.originalHostCoefficient_pos hU).le
    _ = E.coefficientEnvelope U * (S.order : ℝ) ^ h := by
      unfold originalHostCoefficient
      rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos (by positivity) H))]
    _ ≤ E.coefficient S.alphabet * (S.order : ℝ) ^ h :=
      mul_le_mul_of_nonneg_right (E.coefficientEnvelope_le S hcomplex) (by positivity)

theorem count_in_original_host (E : FaceRealizationCountingParameters.{u} r H dmin)
    {Host : Type v} [Fintype Host] [DecidableEq Host] (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) {σ β : ℝ} {U : ℕ}
    (hU : 0 < U) (hcomplex : S.complexity ≤ U) (hdiscard : S.DiscardBudget (1 / 2))
    (hgood : S.Good (E.tests S.alphabet)
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β)
    (horder : E.cutoff S.alphabet ≤ S.order)
    (h : ℕ) (hh : h ≤ H) (F : KGraph (r + 2) (Fin h)) (τ : Fin h → S.Index)
    (labels : Finset (Fin h) → FacePalette.Profile (faceAlphabet r S.alphabet))
    (hallow : ∀ Y ∈ F.edges, (E.geometryPalette S G).RealizationAllows τ labels Y) :
    ∃ A : Finset (KGraph.Embedding F G),
      E.originalHostCoefficient U * (Fintype.card Host : ℝ) ^ h ≤ A.card ∧
      ∀ f ∈ A, ∀ j, ∃ x : S.Vertex (τ j), f j = S.embedding ⟨τ j, x⟩ := by
  obtain ⟨A, hA, htypes⟩ := count_in_geometry (r := r) (H := H) (dmin := dmin)
    (Host := Host) (σ := σ) (β := β)
    E S G hgood horder h hh F τ labels hallow
  exact ⟨A, (E.originalHostCoefficient_count_le S hU hcomplex hdiscard hh).trans hA, htypes⟩

end SingletonTransfer.Regularity.ComplexPartition.FaceRealizationCountingParameters
