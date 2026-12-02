module

public import SingletonTransfer.Palette.ShadowAvoidanceDegree
public import SingletonTransfer.Palette.CompatibilityMass
public import SingletonTransfer.Weighted.MixingKernel
public import SingletonTransfer.Theorems.ExactCliqueMarginals

/-!
# Positive weighted average coordinate degrees

The average condition supplies the actual dense shadow, compatibility
kernel, and exact clique marginals used by the vertex-pair selector.
No optimality or stationarity of the given weight is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

def averageCoordinateDegree (P : Palette 3 V) (μ : V → ℝ) (x : V) : ℝ :=
  (1 / 3 : ℝ) * ∑ s : Fin 3, conditionalDegree P μ s x

def AverageCoordinateDegreeAbove (P : Palette 3 V) (μ : V → ℝ) (d : ℝ) : Prop :=
  ∀ x, 0 < μ x → d < averageCoordinateDegree P μ x

omit [Fintype V] in
theorem CoordinateDegreeAtLeast.average_le {P : Palette 3 V} {μ : V → ℝ} {d : ℝ}
    (h : P.CoordinateDegreeAtLeast μ d) {x : V} (hx : 0 < μ x) :
    d ≤ averageCoordinateDegree P μ x := by
  have hs : (∑ _s : Fin 3, d) ≤ ∑ s : Fin 3, conditionalDegree P μ s x :=
    Finset.sum_le_sum fun s _ => h s x hx
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  dsimp only [averageCoordinateDegree]
  linarith only [hs]

theorem mean_averageCoordinateDegree (P : Palette 3 V) (μ : V → ℝ) :
    mean μ (averageCoordinateDegree P μ) = P.weightedValue μ := by
  unfold averageCoordinateDegree mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (s : Fin 3) : (∑ x, μ x * ((1 / 3 : ℝ) * conditionalDegree P μ s x)) =
      (1 / 3 : ℝ) * P.weightedValue μ := by
    rw [← mean_conditionalDegree P μ s]
    unfold mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem AverageCoordinateDegreeAbove.lt_weightedValue {P : Palette 3 V} {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) {d : ℝ} (h : P.AverageCoordinateDegreeAbove μ d) :
    d < P.weightedValue μ := by
  rw [← mean_averageCoordinateDegree P μ]
  have hdiff : 0 < ∑ x, μ x * (averageCoordinateDegree P μ x - d) := by
    have hex : ∃ x, 0 < μ x := by
      by_contra! hn
      have hz : (∑ x, μ x) ≤ 0 := Finset.sum_nonpos fun x _ => hn x
      linarith only [hμ.2, hz]
    obtain ⟨x, hx⟩ := hex
    apply Finset.sum_pos'
    · intro y _
      by_cases hy : 0 < μ y
      · exact mul_nonneg (hμ.1 y) (sub_nonneg.mpr (h y hy).le)
      · have hz : μ y = 0 := le_antisymm (le_of_not_gt hy) (hμ.1 y)
        rw [hz, zero_mul]
    · exact ⟨x, Finset.mem_univ _, mul_pos hx (sub_pos.mpr (h x hx))⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul] at hdiff
  exact sub_pos.mp hdiff

def shadowNonneighbors (P : Palette 3 V) (x : V) : Finset V :=
  Finset.univ.filter fun y => ¬ P.Cooccurs x y

@[simp] theorem mem_shadowNonneighbors (P : Palette 3 V) (x y : V) :
    y ∈ P.shadowNonneighbors x ↔ ¬ P.Cooccurs x y := by
  simp only [shadowNonneighbors, Finset.mem_filter, Finset.mem_univ, true_and]

theorem averageCoordinateDegree_le_shadow_bound (P : Palette 3 V)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (x : V) :
    averageCoordinateDegree P μ x ≤ (1 - mass μ (P.shadowNonneighbors x)) ^ 2 := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun s _ =>
    conditionalDegree_le_square_compl_mass P hμ s x (P.shadowNonneighbors x)
      (fun y hy => (P.mem_shadowNonneighbors x y).mp hy))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  dsimp only [averageCoordinateDegree]
  linarith only [hs]

/-- A strict squared-degree lower bound controls the literal missing
shadow mass at every positive color. -/
theorem shadowNonneighbors_mass_lt {P : Palette 3 V} {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) {d b : ℝ} (hb : b ≤ 1)
    (hdb : (1 - b) ^ 2 ≤ d) (hdeg : P.AverageCoordinateDegreeAbove μ d)
    {x : V} (hx : 0 < μ x) : mass μ (P.shadowNonneighbors x) < b := by
  have hlow := hdeg x hx
  have hupp := averageCoordinateDegree_le_shadow_bound P hμ x
  have hm := mass_le_one hμ (P.shadowNonneighbors x)
  by_contra hnot
  have hle := le_of_not_gt hnot
  have hs : (1 - mass μ (P.shadowNonneighbors x)) ^ 2 ≤ (1 - b) ^ 2 := by
    apply sq_le_sq₀ (sub_nonneg.mpr hm) (sub_nonneg.mpr hb) |>.mpr
    linarith only [hle]
  exact (not_lt_of_ge (hupp.trans (hs.trans hdb))) hlow

/-- Arbitrary positive weights with large average degrees admit genuine
stationary supported kernels; no maximization assumption is used. -/
theorem exists_compatibilityKernel_of_average (P : Palette 3 V)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : 6 * δ ≤ 1 / 3)
    (hdeg : ∀ x, 1 - δ ≤ averageCoordinateDegree P μ x) :
    ∃ K : V → V → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported P.Compatible K ∧
      DoublyStochastic μ K ∧ MeanZeroBound μ K (18 * δ) ∧ ∀ x y, K x y = K y x := by
  have hsym : Std.Symm P.Compatible := by
    constructor
    intro x y h s t hst
    obtain ⟨a, ha, ht, hs⟩ := h t s hst.symm
    exact ⟨a, ha, hs, ht⟩
  have hrow (x : V) : rowMass μ (missing P.Compatible) x ≤ 6 * δ := by
    have hcompat := compatibility_missing_mass_le (Hom.refl P) hμ x
    have hs : (∑ s : Fin 3, (1 - conditionalDegree P μ s x)) =
        3 - ∑ s : Fin 3, conditionalDegree P μ s x := by simp [Finset.sum_sub_distrib]
    have hd := hdeg x
    dsimp only [averageCoordinateDegree] at hd
    change (∑ y, if P.Compatible x y then 0 else μ y) ≤ _ at hcompat
    rw [hs] at hcompat
    norm_num only [Nat.cast_ofNat] at hcompat
    have hform : rowMass μ (missing P.Compatible) x =
        ∑ y, if P.Compatible x y then 0 else μ y := by
      simp only [rowMass, missing, mul_ite, mul_zero, mul_one]
    rw [hform]
    linarith only [hcompat, hd]
  obtain ⟨K, hK, hsupport, hDS, hmean, hsymK⟩ :=
    exists_symmetric_mixingKernel hμ hpos P.Compatible hsym (by positivity : 0 < 6 * δ) hsmall hrow
  exact ⟨K, hK, hsupport, hDS, by simpa only [show 3 * (6 * δ) = 18 * δ by ring] using hmean, hsymK⟩

end SingletonTransfer.Palette
