module

public import SingletonTransfer.Palette.CoreAxisRegularCoordinate
public import SingletonTransfer.Palette.CoreAxisSamplingBudget
public import SingletonTransfer.Hypergraph.ProductRootConcentration

/-! # The actual arbitrary-uniformity product selector for face palettes

The order is chosen before the number of factors, their complete face
alphabets, their prescribed cores, and the coloring of the actual type space.
The only palette hypotheses are its support degrees, literal prescribed
neighborhoods, and an actual exact-marginal distribution on colored cliques.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z y

theorem exists_higher_face_product_selector_order (m q h T : ℕ)
    {r ξ η : ℝ} (hr : 0 < r) (hradius : r < KGraph.productClosureRadius (1 / 2))
    (hξ : 0 < ξ) (hcap : (q : ℝ) * (r + r ^ 2 / 100) < 1)
    (hcover : 2 * η + (q : ℝ) * ξ < 1 / 4) (hsec : 4 * ξ < 3 * r / 50)
    (hT : h ≤ T) (hTpos : 0 < T) (hdata : ((h : ℝ) - 1) / T ≤ η)
    (hsmall : (h : ℝ) * (8 * (104 * η + 2 * (q : ℝ) * ξ) + 136 * r) < 1)
    (hc : 1 ≤ q.choose 2) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X : Type u) [Fintype X] [DecidableEq X],
      N ≤ Fintype.card X → ∀ (t : ℕ) [Nonempty (Fin t)] [Nontrivial (Fin t)]
      (B : Fin t → Type v) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
      (C : ∀ i : Fin t, ProperFace (m + 3) X → Type w) [∀ i J, Nonempty (C i J)]
      (P : ∀ i, CoreFacePalette (m + 2) (B i) X (C i))
      (κ : Type z) (V : κ → Type y) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
      (F : ∀ a, KGraph (m + 3) (V a)) (_a₀ : κ)
      (W : Fin t → Type*) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
      (Q : ∀ i, KGraph (m + 3) (W i))
      (core : ∀ i, KGraph.Embedding
        ((Q i).blowup (LinearChromatic.witnessOrder (m + 2) (q.choose 2))) (P i).core),
      (∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card X)) →
      (∀ i, (P i).aux.UniformCliqueMarginals T) →
      (∀ a, Fintype.card (V a) ≤ h) →
      (∀ i v E (hE : E ∈
          (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc).edges),
        (1 - r) * Fintype.card X ≤ ((P i).links
          (Face.map (coreCloneMap (core i) v) ⟨E,
            (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc).uniform E hE⟩)).card) →
      ∀ χ : TypeSpace B (fun _ => X) → Option (Fin q), Admissible P F χ →
        ∃ j, Nonempty (KGraph.JoinPartition F (Q j) (Fin q)) := by
  obtain ⟨N₁, hN₁, hconcentrate⟩ :=
    KGraph.exists_product_root_concentration_order m q hr hradius hξ hcap hcover hsec
  obtain ⟨e, he, hbudget⟩ := exists_sampling_tolerance (m + 1) hr
  obtain ⟨N₂, hN₂, hN₂large, hsample⟩ := exists_uniform_sampling_order (m + 1) he
  refine ⟨max N₁ N₂, hN₁.trans_le (le_max_left _ _), ?_⟩
  intro X instFin instDec hn t instNonempty instNontrivial B instBFin instBDec C instC P
    κ V instVFin instVDec F a₀ W instWFin instWDec Q core hP hclique horder hlinks χ hχ
  have hn₁ : N₁ ≤ Fintype.card X := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ Fintype.card X := (le_max_right _ _).trans hn
  let instX : Nonempty X := Fintype.card_pos_iff.mp (hN₂.trans_le hn₂)
  have hnlarge : 4 * (m + 1) ≤ Fintype.card X := hN₂large.trans hn₂
  have hm : m + 1 < Fintype.card X := by omega
  let ε : ℝ := 2 * ((m + 1 : ℕ) : ℝ) / Fintype.card X
  have hε := hsample (Fintype.card X) hn₂
  obtain ⟨hmixed, hroot⟩ := hbudget ε hε.1 hε.2
  have herr (d : ℕ) (hd : d ≤ m + 1) : error (Fin d) X ≤ ε := by
    have hn' : Fintype.card (Fin d) < Fintype.card X := by rw [Fintype.card_fin]; omega
    have hl' : 2 * Fintype.card (Fin d) ≤ Fintype.card X := by rw [Fintype.card_fin]; omega
    apply (error_le_two_card_div hn' hl').trans
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by norm_num : (0 : ℝ) ≤ 2))
      (Nat.cast_nonneg _)
  choose ν hν hsupp hmarg using hclique
  have hmass : mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data (auxColor χ)) ≤ η := by
    have hh := hχ.aux_data_mass_mul_le a₀ hν hsupp hmarg
    have horder' : (Fintype.card (V a₀) : ℝ) ≤ h := Nat.cast_le.mpr (horder a₀)
    have hm' : mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data (auxColor χ)) ≤
        ((h : ℝ) - 1) / T :=
      (le_div_iff₀ (Nat.cast_pos.mpr hTpos)).mpr (by linarith only [hh, horder'])
    exact hm'.trans hdata
  obtain ⟨j, L, hexc, hlarge, hdisj⟩ := hconcentrate X t hn₁ (fun i => (P i).aux.support)
    (auxColor χ) hP hχ.aux_root_independent hmass
  have hr3 : r ≤ 1 / 3 := by
    have hr12 : r < 1 / 12 := (lt_min_iff.mp hradius).1
    linarith only [hr12]
  have hqr : (q : ℝ) * r < 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg q)).trans_lt hcap
  have hhigh : ∀ l ∈ L, ∀ a ∈ RootPartition.largeSection (auxColor χ) (uniformWeight X) j l,
      3 / 4 ≤ rootMass χ j l (Sum.inr a) := by
    intro l _ a ha
    rw [rootMass_aux]
    exact (mem_filter.mp ha).2
  have hselect := hχ.exists_core_partition_of_regular_coordinate q (Fintype.card_fin q) hr hr3 hε.1 hP
    (fun _ => hm) (fun d hd _ => herr d hd) hmixed hroot
    hqr j L
    (RootPartition.largeSection (auxColor χ) (uniformWeight X) j) hlarge hhigh hdisj hexc
    (by omega) hc hν hsupp hmarg horder hT hsmall
    (Q j)
  exact ⟨j, hselect (core j) (hlinks j)⟩

end SingletonTransfer.CoreAxis
