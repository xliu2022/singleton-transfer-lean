module

public import SingletonTransfer.Hypergraph.ProductLinkSections
public import SingletonTransfer.Weighted.UniformDenseKernel
public import SingletonTransfer.Weighted.ProductIndependentSets

/-! # Independent and cross-independent bounds for actual anchored product links -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {ι : Type u} {V : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {m : ℕ}

theorem channel_indicator_eq_punctured_mass (hm : ∀ i, m < Fintype.card (V i))
    (U : Finset (∀ i, V i)) (a : ∀ i, Fin m ↪ V i) :
    WeightedChannel.apply (piWeight (fun i => uniformWeight (V i)))
        (WeightedChannel.piKernel (fun i => InjectionChannel.kernel (J := Fin m) (X := V i)))
        (indicator U) a =
      mass (piWeight (fun i => uniformWeight (remaining (a i)))) (puncturedSection U a) := by
  classical
  rw [apply_pi_eq_punctured_mean hm]
  have he : (fun x : ∀ i, remaining (a i) => indicator U (fun i => (x i).val)) =
      indicator (puncturedSection U a) := by
    funext x
    by_cases hx : (fun i => (x i).val) ∈ U
    · have h := (mem_puncturedSection U a x).2 hx
      simp [indicator, hx, h]
    · have h : x ∉ puncturedSection U a := fun h => hx ((mem_puncturedSection U a x).1 h)
      simp [indicator, hx, h]
  rw [he, mean_indicator]

theorem productLink_cross_mass_le (G : ∀ i, KGraph (m + 2) (V i))
    {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card (V i)))
    (hm : ∀ i, m < Fintype.card (V i)) (a : ∀ i, Fin m ↪ V i)
    (A B : Finset (∀ i, remaining (a i)))
    (hcross : ∀ x ∈ A, ∀ y ∈ B, ¬ ∀ i, (G i).anchoredLink (a i) (x i) (y i)) :
    mass (piWeight (fun i => uniformWeight (remaining (a i)))) A *
      mass (piWeight (fun i => uniformWeight (remaining (a i)))) B ≤ 9 * r ^ 2 := by
  classical
  let instRem (i : ι) : Nonempty (remaining (a i)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe, card_remaining, Fintype.card_fin]
    exact Nat.sub_pos_of_lt (hm i))
  have hker (i : ι) := GraphExpansion.exists_uniform_mixingKernel
    ((G i).anchoredLink (a i)) ((G i).anchoredLink_symmetric (a i)) hr hr3
    ((hG i).anchoredLink_relative_degree (by linarith) (a i))
  choose K hpos hsupp hstat hbound using hker
  let μ := piWeight (fun i => uniformWeight (remaining (a i)))
  have hμ : Palette.IsProbabilityWeight μ :=
    isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
  have hcrossK : ∀ x ∈ A, ∀ y ∈ B, piKernel K x y = 0 := by
    intro x hx y hy
    exact piKernel_supported hsupp x y (hcross x hx y hy)
  by_cases ha : mass μ A = 0
  · change mass μ A * mass μ B ≤ _
    rw [ha, zero_mul]
    positivity
  · have hapos : 0 < mass μ A := lt_of_le_of_ne (mass_nonneg hμ.1 A) (Ne.symm ha)
    have hb := cross_mass_le_pi (fun _ => isProbabilityWeight_uniformWeight)
      hstat hpos hbound A B hcrossK hapos
    have hp := (le_div_iff₀ hapos).mp hb
    change mass μ A * mass μ B ≤ _
    nlinarith only [hp]

variable [Nonempty ι]

theorem Independent.punctured_mass_le {G : ∀ i, KGraph (m + 2) (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi G).Independent U)
    {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card (V i)))
    (hm : ∀ i, m < Fintype.card (V i)) (a : ∀ i, Fin m ↪ V i)
    (ha : ∀ j, point a j ∈ U) :
    mass (piWeight (fun i => uniformWeight (remaining (a i)))) (puncturedSection U a) ≤ r := by
  classical
  let instRem (i : ι) : Nonempty (remaining (a i)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe, card_remaining, Fintype.card_fin]
    exact Nat.sub_pos_of_lt (hm i))
  have hc := GraphExpansion.independent_dense_pi_card_le hr hrhalf
    (fun i => (G i).anchoredLink_symmetric (a i))
    (fun i => (hG i).anchoredLink_relative_degree (by linarith) (a i))
    (hU.punctured_link a ha)
  rw [pi_uniformWeight]
  simp only [mass, uniformWeight, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (∀ i, remaining (a i))))).2
  simpa only [mul_comm] using hc

end SingletonTransfer.KGraph
