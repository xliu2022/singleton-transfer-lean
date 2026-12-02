module

public import SingletonTransfer.Hypergraph.ProductLinkBounds
public import SingletonTransfer.Weighted.FirstEnergySampling
public import SingletonTransfer.Weighted.ConditionalFirstEnergy
public import SingletonTransfer.Weighted.SpectralLowerBound

/-! # Actual first-level energy in punctured ordinary links -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {ι : Type u} {V : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {m : ℕ}

theorem indicator_puncturedSection (U : Finset (∀ i, V i)) (a : ∀ i, Fin m ↪ V i) :
    (fun x : ∀ i, remaining (a i) => indicator U (fun i => (x i).val)) =
      indicator (puncturedSection U a) := by
  classical
  funext x
  by_cases hx : (fun i => (x i).val) ∈ U
  · have h := (mem_puncturedSection U a x).2 hx
    simp [indicator, hx, h]
  · have h : x ∉ puncturedSection U a := fun h => hx ((mem_puncturedSection U a x).1 h)
    simp [indicator, hx, h]

theorem conditional_firstEnergy_eq_punctured (hm : ∀ i, m < Fintype.card (V i))
    (U : Finset (∀ i, V i)) (a : ∀ i, Fin m ↪ V i) :
    firstEnergy (fun i => WeightedChannel.conditionalWeight (uniformWeight (V i))
      (InjectionChannel.kernel (J := Fin m) (X := V i)) (a i)) (indicator U) =
    firstEnergy (fun i => uniformWeight (remaining (a i))) (indicator (puncturedSection U a)) := by
  have he : (fun i => WeightedChannel.conditionalWeight (uniformWeight (V i))
      (InjectionChannel.kernel (J := Fin m) (X := V i)) (a i)) =
      fun i => Palette.pushWeight (Subtype.val : remaining (a i) → V i)
        (uniformWeight (remaining (a i))) := by
    funext i
    exact rowWeight_eq_pushWeight i (by simpa using hm i) (a i)
  rw [he, firstEnergy_pushWeight_pi, indicator_puncturedSection]

variable [Nonempty ι]

theorem Independent.punctured_firstEnergy_lower {G : ∀ i, KGraph (m + 2) (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi G).Independent U)
    {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card (V i)))
    (hm : ∀ i, m < Fintype.card (V i)) (a : ∀ i, Fin m ↪ V i)
    (ha : ∀ j, point a j ∈ U) :
    (mass (piWeight (fun i => uniformWeight (remaining (a i)))) (puncturedSection U a)) ^ 2 ≤
      (3 * r) * firstEnergy (fun i => uniformWeight (remaining (a i)))
        (indicator (puncturedSection U a)) +
      (3 * r) ^ 2 * mass (piWeight (fun i => uniformWeight (remaining (a i))))
        (puncturedSection U a) := by
  classical
  let instRem (i : ι) : Nonempty (remaining (a i)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe, card_remaining, Fintype.card_fin]
    exact Nat.sub_pos_of_lt (hm i))
  have hker (i : ι) := GraphExpansion.exists_uniform_mixingKernel
    ((G i).anchoredLink (a i)) ((G i).anchoredLink_symmetric (a i)) hr hr3
    ((hG i).anchoredLink_relative_degree (by linarith) (a i))
  choose K hpos hsupp hstat hbound using hker
  have hind := hU.punctured_link a ha
  have hkernel : ∀ x ∈ puncturedSection U a, ∀ y ∈ puncturedSection U a, piKernel K x y = 0 := by
    intro x hx y hy
    exact piKernel_supported hsupp x y (hind x hx y hy)
  have h := independent_spectral_lower_bound (fun _ => isProbabilityWeight_uniformWeight)
    hstat hpos hbound (by positivity : 0 ≤ 3 * r) (puncturedSection U a) hkernel
  rwa [← firstEnergy_eq_normSq (fun _ => isProbabilityWeight_uniformWeight)] at h

end SingletonTransfer.KGraph
