module

public import SingletonTransfer.Hypergraph.ProductLinkBounds
public import SingletonTransfer.Weighted.ChannelObstruction
public import SingletonTransfer.Weighted.HypergraphIndependentNumeric

/-!
# The actual independent-set measure bound for dense hypergraph products

The original factors have minimum coface degree at least `(1-r)` times their
orders. Uniform injection anchors give a positive event on which the section
is independent in the genuine ordinary links. Tóth's proved finite product
bound and the proved channel variance estimate then force mass at most
`r + r²/100`. No independent-set or conditioning oracle remains.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {ι : Type u} {V : ι → Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {m : ℕ}

theorem Independent.product_mass_le_close {G : ∀ i, KGraph (m + 2) (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi G).Independent U) (hmpos : 1 ≤ m)
    {r ε : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) (hε : 0 ≤ ε)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card (V i)))
    (hm : ∀ i, m < Fintype.card (V i))
    (herr : ∀ j ≤ m, ∀ i, error (Fin j) (V i) ≤ ε)
    (hsmall₁ : (m : ℝ) * ε ≤ r ^ m / 2)
    (hsmall₂ : 20000 * ε ^ 2 ≤ r ^ (m + 3)) :
    mass (piWeight (fun i => uniformWeight (V i))) U ≤ r + r ^ 2 / 100 := by
  classical
  let instVertex (i : ι) : Nonempty (V i) :=
    Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hm i))
  let instAnchor (i : ι) : Nonempty (Fin m ↪ V i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (hm i).le)
  let μ := piWeight (fun i => uniformWeight (V i))
  let ν := piWeight (fun i => uniformWeight (Fin m ↪ V i))
  let s := mass μ U
  let E := anchorEvent (fun _ : Fin m => U)
  have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_pi
    (fun _ => isProbabilityWeight_uniformWeight)
  have hν : Palette.IsProbabilityWeight ν := isProbabilityWeight_pi
    (fun _ => isProbabilityWeight_uniformWeight)
  by_cases hs : s ≤ r
  · exact hs.trans (by nlinarith [sq_nonneg r])
  have hrs : r < s := lt_of_not_ge hs
  have hspos : 0 < s := hr.trans hrs
  have hE := anchorEvent_mass_lower hε (fun i => (hm i).le)
    (fun j hj => herr j hj.le) (fun _ : Fin m => U)
  have hE' : s ^ m - (m : ℝ) * ε ≤ mass ν E := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hE
  have hpower : r ^ m ≤ s ^ m := pow_le_pow_left₀ hr.le hrs.le m
  have hP : s ^ m / 2 ≤ mass ν E := by linarith
  have hPpos : 0 < mass ν E := (div_pos (pow_pos hspos m) (by norm_num)).trans_le hP
  have hstat := WeightedChannel.Stationary.pi (fun i =>
    stationary (J := Fin m) (X := V i) (by simpa using hm i))
  have hbound := meanZeroBound_pi (A := fun _ : ι => Fin m)
    (fun i => by simpa using hm i) (herr m le_rfl)
  have hf0 (x : ∀ i, V i) : 0 ≤ indicator U x := by
    by_cases hx : x ∈ U <;> simp [indicator, hx]
  have hf1 (x : ∀ i, V i) : indicator U x ≤ 1 := by
    by_cases hx : x ∈ U <;> simp [indicator, hx]
  have hsupp : ∀ a ∈ E,
      WeightedChannel.apply μ
        (WeightedChannel.piKernel (fun i => InjectionChannel.kernel (J := Fin m) (X := V i)))
        (indicator U) a ≤ r := by
    intro a ha
    rw [channel_indicator_eq_punctured_mass hm]
    exact hU.punctured_mass_le hr hrhalf hG hm a ((mem_anchorEvent _ a).1 ha)
  have hvariance := hbound.event_suppression hμ hν.1 hstat (indicator U) hf0 hf1 E hPpos
    (by simpa only [mean_indicator] using hrs) hsupp
  have hv : (s - r) ^ 2 * mass ν E ≤ ε ^ 2 * s := by
    simpa only [mean_indicator] using hvariance
  have hscaled := mul_le_mul_of_nonneg_left hP (sq_nonneg (s - r))
  have hsq : (s - r) ^ 2 * s ^ m ≤ 2 * ε ^ 2 * s := by nlinarith only [hscaled, hv]
  exact hypergraph_independent_mass_numeric hmpos hr hrs hsq hsmall₂

end SingletonTransfer.KGraph
