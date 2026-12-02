module

public import SingletonTransfer.Palette.CoreAxisCloneSelection
public import SingletonTransfer.Palette.CoreAxisCorePartition

/-! # A concentrated auxiliary coordinate yields the actual prescribed core partition -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m T h : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_core_partition_of_regular_coordinate (hχ : Admissible P F χ)
    (q : ℕ) (hqcard : Fintype.card R = q)
    {r ε B₁ : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hmixed : (m : ℝ) * ε + 4 * ε ^ 2 / (128 * r ^ 2) +
      4 * ε ^ 2 / (3 / 4) < (128 * r ^ 2) ^ m)
    (hroot : (m : ℝ) * ε + 4 * ε ^ 2 / (8 * r) + 4 * ε ^ 2 / (8 * r) < (8 * r) ^ m)
    (hqr : (q : ℝ) * r < 1)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (hexc : ((Lᶜ).card : ℝ) * r < B₁)
    (hs : 2 ≤ m + 1) (hc : 1 ≤ q.choose 2)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (horder : ∀ a, Fintype.card (V a) ≤ h) (hT : h ≤ T)
    (hsmall : (h : ℝ) * (8 * B₁ + 136 * r) < 1)
    {W : Type*} [Fintype W] [DecidableEq W] (Q : KGraph (m + 2) W)
    (core : KGraph.Embedding
      (Q.blowup (LinearChromatic.witnessOrder (m + 1) (q.choose 2))) (P j).core)
    (hlinks : ∀ v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 1) (q.choose 2) hs hc).edges),
      (1 - r) * Fintype.card (A j) ≤ ((P j).links
        (Face.map (coreCloneMap core v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 1) (q.choose 2) hs hc).uniform E hE⟩)).card) :
    Nonempty (KGraph.JoinPartition F Q R) := by
  subst q
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨f, hfew⟩ := hχ.exists_selected_core_with_few_candidates hr hr3 hε hP hm herr
    (by positivity : 0 < 128 * r ^ 2) (by nlinarith only [hsq]) hmixed
    j L D hD hhigh hdisj hs hc Q core hlinks
  have hBpos : 0 < B₁ := (show 0 ≤ ((Lᶜ).card : ℝ) * r by positivity).trans_lt hexc
  have hsum : ((Lᶜ).card : ℝ) * (8 * r) + 8 * r +
      (Fintype.card R : ℝ) * (128 * r ^ 2) ≤ 8 * B₁ + 136 * r := by
    have hmul := mul_le_mul_of_nonneg_right hqr.le hr.le
    have hex := mul_lt_mul_of_pos_left hexc (by norm_num : (0 : ℝ) < 8)
    nlinarith only [hmul, hex]
  apply hχ.exists_core_partition_of_few_candidates hr hr3 hε hP hm herr
    (by positivity : 0 < 8 * r) (by positivity : 0 ≤ 128 * r ^ 2)
    (by nlinarith only [hsq]) hroot j L Q f hfew hsum hν hsupp hmarg
    (fun a => (horder a).trans hT)
  intro a
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (horder a))
    (show 0 ≤ 8 * B₁ + 136 * r by positivity)
  exact hh.trans_lt hsmall

end SingletonTransfer.CoreAxis
