module

public import SingletonTransfer.Palette.CopyCounts
public import SingletonTransfer.Reduced.SamplingProducts
public import SingletonTransfer.Weighted.FiniteMeanInstances

/-! Continuous actual homomorphism densities and exact clone pushforwards. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {I : Type u} {V : Type v} {W : Type w}
  [Fintype I] [Fintype V] [Fintype W]

omit [Fintype W] in
theorem continuous_homDensity (A : Palette k I) (P : Palette k V) :
    Continuous (homDensity A P) := by
  unfold homDensity mass piWeight
  apply continuous_finsetSum
  intro f _
  exact continuous_finsetProd _ (fun i _ => continuous_apply (f i))

theorem homDensity_clone (A : Palette k I) (P : Palette k V) (g : W → V) (μ : W → ℝ) :
    homDensity A (P.clone g) μ = homDensity A P (pushWeight g μ) := by
  classical
  rw [homDensity_eq_mean,homDensity_eq_mean,← pushWeight_pi_map (fun _ : I => g),mean_pushWeight]
  apply congrArg (mean (piWeight (fun _ : I => μ)))
  funext f
  simp only [indicator,mem_homFunctions,mem_clone,Function.comp_def]

omit [Fintype W] in
theorem homDensity_nonneg (A : Palette k I) (P : Palette k V) {μ : V → ℝ}
    (hμ : ∀ v, 0 ≤ μ v) : 0 ≤ homDensity A P μ :=
  mass_nonneg (fun f => Finset.prod_nonneg fun i _ => hμ (f i)) _

omit [Fintype W] in
theorem homDensity_mono (A : Palette k I) {P Q : Palette k V}
    (hPQ : P.tuples ⊆ Q.tuples) {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    homDensity A P μ ≤ homDensity A Q μ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    exact mem_homFunctions.mpr (fun t ht => hPQ (mem_homFunctions.mp hf t ht))
  · intro f _ _
    exact Finset.prod_nonneg fun i _ => hμ (f i)

omit [Fintype V] [Fintype W] in
theorem homDensity_uniformFin (A : Palette k I) {n : ℕ} (P : Palette k (Fin n)) :
    homDensity A P (uniformFinWeight n) =
      ((homFunctions A P).card : ℝ)/(n : ℝ)^Fintype.card I := by
  simp only [homDensity,mass,piWeight,uniformFinWeight,Finset.prod_const,Finset.card_univ,
    one_div_pow,Finset.sum_const,nsmul_eq_mul,mul_one_div]

omit [Fintype V] [Fintype W] in
theorem embedding_count_le_uniform_homDensity (A : Palette k I) {n : ℕ}
    (P : Palette k (Fin n)) :
    ((embeddingFunctions A P).card : ℝ)/(n : ℝ)^Fintype.card I ≤
      homDensity A P (uniformFinWeight n) := by
  rw [homDensity_uniformFin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show embeddingFunctions A P ⊆ homFunctions A P from
    fun _ hf => (mem_embeddingFunctions.mp hf).2 |> mem_homFunctions.mpr)

end SingletonTransfer.Palette
