module

public import SingletonTransfer.Cherry.K5LeftMixedHoles
public import SingletonTransfer.Cherry.K5MiddleMixedHoles

/-!
# Actual holes from mixed neighbourhoods

A first anchor, respectively an anchor between each consecutive pair of
retained indices, turns the ordered sparsity conclusions into symmetric
pair-sets. Completion density gives their width. Every prescribed lower
bound outside two old holes is retained on every distinct pair.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

open Finset WeightedKernel K5Averaging Palette

universe u v
attribute [local instance] Classical.propDecidable

namespace PairSet

def ofOrdered {I : Type u} [LinearOrder I] {X : Type v}
    (F : I → I → Finset X) : PairSet I X where
  sets i j := if i < j then F i j else F j i
  symmetric i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, ite_true, not_lt_of_ge h.le, ite_false]
    · rfl
    · simp only [h, ite_true, not_lt_of_ge h.le, ite_false]

@[simp] theorem ofOrdered_apply {I : Type u} [LinearOrder I] {X : Type v}
    (F : I → I → Finset X) {i j : I} (hij : i < j) :
    ofOrdered F i j = F i j := by simp only [ofOrdered, hij, ite_true]

end PairSet

namespace PairSystem

variable {I : Type u} [LinearOrder I] {X : Type v} [Fintype X]

theorem exists_interlaced_subset (t : ℕ) (J : Finset I) (hJ : 2 * t + 1 ≤ J.card) :
    ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧ ∃ anchor : I → I,
      ∀ i ∈ K, anchor i ∈ J ∧ i < anchor i ∧ ∀ j ∈ K, i < j → anchor i < j := by
  let f : Fin (2 * t + 1) ↪o I :=
    (Fin.castLEOrderEmb hJ).trans (J.orderEmbOfFin rfl)
  have hf (a : Fin (2 * t + 1)) : f a ∈ J :=
    J.orderEmbOfFin_mem rfl (Fin.castLE hJ a)
  let even : Fin t ↪o Fin (2 * t + 1) := OrderEmbedding.ofStrictMono
    (fun a => ⟨2 * a.val, by omega⟩) (by
      intro a b hab
      change 2 * a.val < 2 * b.val
      omega)
  let odd (a : Fin t) : Fin (2 * t + 1) := ⟨2 * a.val + 1, by omega⟩
  let e : Fin t ↪o I := even.trans f
  let K := univ.map e.toEmbedding
  let anchor : I → I := Function.extend e (fun a => f (odd a)) (fun _ => f 0)
  have ha (a : Fin t) : anchor (e a) = f (odd a) := e.injective.extend_apply _ _ a
  refine ⟨K, ?_, ?_, anchor, ?_⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    exact hf (even a)
  · simp only [K, card_map, card_univ, Fintype.card_fin]
  · intro i hi
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    change anchor (e a) ∈ J ∧ e a < anchor (e a) ∧
      ∀ j ∈ K, e a < j → anchor (e a) < j
    rw [ha]
    refine ⟨hf _, f.strictMono ?_, ?_⟩
    · change 2 * a.val < 2 * a.val + 1
      omega
    · intro j hj hij
      obtain ⟨b, _, rfl⟩ := mem_map.mp hj
      have hab : a < b := e.lt_iff_lt.mp hij
      apply f.strictMono
      change 2 * a.val + 1 < 2 * b.val
      omega

theorem exists_left_anchored_growth_hole (t : ℕ) {error ε γ : ℝ}
    (herror : 0 < error) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Φ Ψ : PairSet I X) (Q R : I → I → X),
        N ≤ J.card → A.Wicked μ ε →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
          i < j → j < k → k < l → ε ≤ mass μ (A.link Q k i j ∩ A.link R l i j)) →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
          γ / 2 ≤ mass μ (A.neighbourhood i j k (Q i j) (R i k) \ (Φ j k ∪ Ψ j k))) →
        ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧ ∃ Ω : PairSet I X,
          A.Hole μ K Ω error (1 / 3 + ε) ∧
          ∀ i ∈ K, ∀ j ∈ K, i ≠ j → γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j)) := by
  obtain ⟨N, hN⟩ := exists_left_mixed_link_sparse.{u,v} (2 * (t + 1)) hε herror
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ J Φ Ψ Q R hJ hw heq hout
  obtain ⟨H, hHJ, hcH, hsparse⟩ := hN I X A μ hμ J Q R hJ hw heq
  obtain ⟨B, hBH, hcB, horder⟩ := Ramsey.exists_ordered_blocks 2 (t + 1) I H (by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B 0).card by rw [hcB]; omega)
  obtain ⟨K, hK, hcK⟩ := exists_subset_card_eq (show t ≤ (B 1).card by rw [hcB]; omega)
  have hKH : K ⊆ H := hK.trans (hBH 1)
  have hxH : x ∈ H := hBH 0 hx
  have hxlt (i : I) (hi : i ∈ K) : x < i := horder 0 1 (by decide) x hx i (hK hi)
  let Ω : PairSet I X := PairSet.ofOrdered (fun i j => A.neighbourhood x i j (Q x i) (R x j))
  have hΩ {i j : I} (hij : i < j) : Ω i j = A.neighbourhood x i j (Q x i) (R x j) :=
    PairSet.ofOrdered_apply _ hij
  have hp (i : I) (hi : i ∈ K) (j : I) (hj : j ∈ K) (hij : i < j) :
      (1 / 3 + ε ≤ mass μ (Ω i j)) ∧
        γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j)) := by
    rw [hΩ hij]
    constructor
    · rw [mass_neighbourhood]
      exact hw.1 x i j (hxlt i hi).ne (hxlt j hj).ne hij.ne _ _
    · exact hout x (hHJ hxH) i (hHJ (hKH hi)) j (hHJ (hKH hj)) (hxlt i hi) hij
  have hpall (i : I) (hi : i ∈ K) (j : I) (hj : j ∈ K) (hij : i ≠ j) :
      (1 / 3 + ε ≤ mass μ (Ω i j)) ∧
        γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j)) := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hp i hi j hj hij
    · rw [Ω.symmetric i j, Φ.symmetric i j, Ψ.symmetric i j]
      exact hp j hj i hi hji
  refine ⟨K, hKH.trans hHJ, hcK, Ω, ⟨fun i hi j hj hij => (hpall i hi j hj hij).1, ?_⟩,
    fun i hi j hj hij => (hpall i hi j hj hij).2⟩
  intro i hi j hj k hk hij hik hjk
  refine A.pairSetMass_prop_of_ordered μ Ω K (fun z => z ≤ error) ?_
    i j k hi hj hk hij hik hjk
  intro i hi j hj k hk hij hjk
  change A.tripleMass μ i j k (Ω i j) (Ω i k) (Ω j k) ≤ error
  rw [hΩ hij, hΩ (hij.trans hjk), hΩ hjk]
  exact hsparse x hxH i (hKH hi) j (hKH hj) k (hKH hk) (hxlt i hi) hij hjk

theorem exists_middle_anchored_growth_hole (t : ℕ) {error ε γ : ℝ}
    (herror : 0 < error) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Φ Ψ : PairSet I X) (Q S : I → I → X),
        N ≤ J.card → A.Wicked μ ε →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
          i < j → j < k → k < l →
          ε ≤ mass μ (A.link (fun a b => Q b a) i j k ∩ A.link S l j k)) →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J,
          i < j → j < k → k < l →
          ε ≤ mass μ (A.link (fun a b => S b a) i k l ∩ A.link (fun a b => S b a) j k l)) →
        (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
          γ / 2 ≤ mass μ (A.neighbourhood j i k (Q i j) (S j k) \ (Φ i k ∪ Ψ i k))) →
        ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧ ∃ Ω : PairSet I X,
          A.Hole μ K Ω error (1 / 3 + ε) ∧
          ∀ i ∈ K, ∀ j ∈ K, i ≠ j → γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j)) := by
  obtain ⟨N, hN⟩ := exists_middle_mixed_link_sparse.{u,v} (2 * t + 1) hε herror
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ J Φ Ψ Q S hJ hw hQS hSS hout
  obtain ⟨H, hHJ, hcH, hsparse⟩ := hN I X A μ hμ J Q S hJ hw hQS hSS
  obtain ⟨K, hKH, hcK, anchor, ha⟩ := exists_interlaced_subset t H (by omega)
  let Ω : PairSet I X := PairSet.ofOrdered
    (fun i j => A.neighbourhood (anchor i) i j (Q i (anchor i)) (S (anchor i) j))
  have hΩ {i j : I} (hij : i < j) :
      Ω i j = A.neighbourhood (anchor i) i j (Q i (anchor i)) (S (anchor i) j) :=
    PairSet.ofOrdered_apply _ hij
  have hp (i : I) (hi : i ∈ K) (j : I) (hj : j ∈ K) (hij : i < j) :
      (1 / 3 + ε ≤ mass μ (Ω i j)) ∧
        γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j)) := by
    rw [hΩ hij]
    constructor
    · rw [mass_neighbourhood]
      exact hw.1 (anchor i) i j (ha i hi).2.1.ne' ((ha i hi).2.2 j hj hij).ne hij.ne _ _
    · exact hout i (hHJ (hKH hi)) (anchor i) (hHJ (ha i hi).1) j (hHJ (hKH hj))
        (ha i hi).2.1 ((ha i hi).2.2 j hj hij)
  have hpall (i : I) (hi : i ∈ K) (j : I) (hj : j ∈ K) (hij : i ≠ j) :
      (1 / 3 + ε ≤ mass μ (Ω i j)) ∧
        γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j)) := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hp i hi j hj hij
    · rw [Ω.symmetric i j, Φ.symmetric i j, Ψ.symmetric i j]
      exact hp j hj i hi hji
  refine ⟨K, hKH.trans hHJ, hcK, Ω, ⟨fun i hi j hj hij => (hpall i hi j hj hij).1, ?_⟩,
    fun i hi j hj hij => (hpall i hi j hj hij).2⟩
  intro i hi j hj k hk hij hik hjk
  refine A.pairSetMass_prop_of_ordered μ Ω K (fun z => z ≤ error) ?_
    i j k hi hj hk hij hik hjk
  intro i hi j hj k hk hij hjk
  change A.tripleMass μ i j k (Ω i j) (Ω i k) (Ω j k) ≤ error
  rw [hΩ hij, hΩ (hij.trans hjk), hΩ hjk]
  exact hsparse i (hKH hi) (anchor i) (ha i hi).1 j (hKH hj) (anchor j) (ha j hj).1
    k (hKH hk) (ha i hi).2.1 ((ha i hi).2.2 j hj hij) (ha j hj).2.1 ((ha j hj).2.2 k hk hjk)

end PairSystem
end SingletonTransfer.Cherry
