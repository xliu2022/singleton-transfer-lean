module

public import SingletonTransfer.Cherry.K5HoleGrowthSampling
public import SingletonTransfer.Cherry.K5HoleUnionAlternative
public import SingletonTransfer.Cherry.K5AnchoredMixedHoles

/-! The geometric construction and union increment for Lemma 4.17. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset K5Averaging Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

theorem neighbourhood_swap_last (A : PairSystem I X) (i j k : I) (a b : X) :
    A.neighbourhood i j k a b = A.neighbourhood i k j b a := by
  ext c
  simp only [mem_neighbourhood]
  exact A.swap_last i j k a b c

omit [Fintype X] in
theorem mass_union_add_sdiff (μ : X → ℝ) (S T : Finset X) :
    mass μ (S ∪ T) = mass μ S + mass μ (T \ S) := by
  have hd : Disjoint S (T \ S) := disjoint_left.mpr
    (fun x hx hy => (mem_sdiff.mp hy).2 hx)
  have he : S ∪ (T \ S) = S ∪ T := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  have h := Finset.sum_union (f := μ) hd
  change mass μ (S ∪ (T \ S)) = mass μ S + mass μ (T \ S) at h
  exact he ▸ h

theorem exists_union_growth_step {error ε γ : ℝ}
    (herror : 0 < error) (hε : 0 < ε) (t : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ error ∧ ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ Ω : PairSet I X), N ≤ J.card → A.Wicked μ ε →
        A.Hole μ J Φ ν (1 / 3 + ε) → A.Hole μ J Ψ ν (1 / 3 + ε) →
        A.Hole μ J Ω ν (1 / 3 + ε) → DisjointAt μ J Φ Ψ ε →
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j))) →
        ∃ K : Finset I, K ⊆ J ∧ t ≤ K.card ∧ ∃ Φ' Ψ' : PairSet I X,
          A.Hole μ K Φ' error (1 / 3 + ε) ∧ A.Hole μ K Ψ' error (1 / 3 + ε) ∧
          DisjointAt μ K Φ' Ψ' ε ∧
          ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
            mass μ (Φ i j ∪ Ψ i j) + γ / 2 ≤ mass μ (Φ' i j ∪ Ψ' i j) := by
  obtain ⟨δ, hδ, hδt⟩ := exists_disjoint_union_alternative.{u,v} herror hε
  obtain ⟨N, hN⟩ := hδt t
  let ν := min δ error
  have hνδ : ν ≤ δ := min_le_left _ _
  have hνerror : ν ≤ error := min_le_right _ _
  refine ⟨ν, lt_min hδ herror, hνerror, N, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ Ω hJ hwicked hΦ hΨ hΩ hdisj hout
  obtain ⟨K, hKJ, hK, h | h⟩ := hN I X A μ hμ J Φ Ψ Ω hJ hwicked
    (hΦ.mono hνδ le_rfl) (hΨ.mono hνδ le_rfl) (hΩ.mono hνδ le_rfl) hdisj
  · refine ⟨K, hKJ, hK, Φ ∪ Ω, Ψ, h.1,
      (hΨ.restrict hKJ).mono hνerror le_rfl, h.2, ?_⟩
    intro i hi j hj hij
    have he := mass_union_add_sdiff μ (Φ i j ∪ Ψ i j) (Ω i j)
    have h := hout i (hKJ hi) j (hKJ hj) hij
    have heq : (Φ i j ∪ Ω i j) ∪ Ψ i j = (Φ i j ∪ Ψ i j) ∪ Ω i j := by
      ext x
      simp only [mem_union]
      tauto
    change mass μ (Φ i j ∪ Ψ i j) + γ / 2 ≤ mass μ ((Φ i j ∪ Ω i j) ∪ Ψ i j)
    rw [heq, he]
    linarith
  · refine ⟨K, hKJ, hK, Φ, Ψ ∪ Ω,
      (hΦ.restrict hKJ).mono hνerror le_rfl, h.1, h.2.symm, ?_⟩
    intro i hi j hj hij
    have he := mass_union_add_sdiff μ (Φ i j ∪ Ψ i j) (Ω i j)
    have h := hout i (hKJ hi) j (hKJ hj) hij
    change mass μ (Φ i j ∪ Ψ i j) + γ / 2 ≤ mass μ (Φ i j ∪ (Ψ i j ∪ Ω i j))
    rw [← Finset.union_assoc, he]
    linarith

theorem exists_growth_hole_from_transversals (t : ℕ) {error γ ε : ℝ}
    (herror : 0 < error) (hγ : 0 < γ) (hγε : γ ≤ ε) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (J : Finset I) (Φ Ψ H : PairSet I X) (T : Fin 3 → I → I → X) (r : Fin 3),
      N ≤ J.card → A.Wicked μ ε → HasWidth μ J H (1 / 3 + ε) →
      (∀ s i j, T s i j = T s j i) →
      (∀ s i, i ∈ J → ∀ j ∈ J, i ≠ j → T s i j ∈ H i j) →
      (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i ≠ j → i ≠ k → j ≠ k → ∀ s s',
        ¬ A.Exceptional μ H (γ / 2) i j k (T s i j) (T s' i k)) →
      (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i < j → j < k →
        γ / 2 ≤ A.growthCompletionMass μ Φ Ψ T r i j k) →
      ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧ ∃ Ω : PairSet I X,
        A.Hole μ K Ω error (1 / 3 + ε) ∧
        ∀ i ∈ K, ∀ j ∈ K, i ≠ j → γ / 2 ≤ mass μ (Ω i j \ (Φ i j ∪ Ψ i j)) := by
  have hε : 0 < ε := hγ.trans_le hγε
  obtain ⟨nL, hleft⟩ := exists_left_anchored_growth_hole.{u,v} (γ := γ) t herror hε
  obtain ⟨nM, hmiddle⟩ := exists_middle_anchored_growth_hole.{u,v} (γ := γ) t herror hε
  refine ⟨max nL nM, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ H T r hJ hwicked hwidth hsym hmem havoid hcompletion
  have hlinks := A.inside_avoiding_links_intersect hμ H hγ hγε hwicked.1 hwidth T hsym hmem havoid
  have hflip (s : Fin 3) : (fun i j => T s j i) = T s := by
    funext i j
    exact hsym s j i
  fin_cases r <;> simp only [growthCompletionMass,
    Matrix.cons_val_zero', Matrix.cons_val_succ'] at hcompletion
  · apply hleft I X A μ hμ J Φ Ψ (T 2) (T 1) (by omega) hwicked ?_ hcompletion
    intro i hi j hj k hk l hl hij hjk hkl
    exact hlinks 2 1 hi hj hk hl hij.ne (hij.trans hjk).ne
      ((hij.trans hjk).trans hkl).ne hjk.ne (hjk.trans hkl).ne
  · apply hmiddle I X A μ hμ J Φ Ψ (T 2) (T 0) (by omega) hwicked ?_ ?_ hcompletion
    · intro i hi j hj k hk l hl hij hjk hkl
      simp only [hflip]
      exact hlinks 2 0 hj hk hi hl hjk.ne hij.ne' (hjk.trans hkl).ne
        (hij.trans hjk).ne' hkl.ne
    · intro i hi j hj k hk l hl hij hjk hkl
      simp only [hflip]
      exact hlinks 0 0 hk hl hi hj hkl.ne (hij.trans hjk).ne' hjk.ne'
        ((hij.trans hjk).trans hkl).ne' (hjk.trans hkl).ne'
  · apply hleft Iᵒᵈ X A μ hμ J Φ Ψ (T 0) (T 1)
      ((le_max_left nL nM).trans hJ) hwicked ?_ ?_
    · intro i hi j hj k hk l hl hij hjk hkl
      exact hlinks 0 1 hi hj hk hl hij.ne (hij.trans hjk).ne
        ((hij.trans hjk).trans hkl).ne hjk.ne (hjk.trans hkl).ne
    · intro i hi j hj k hk hij hjk
      have h := hcompletion k hk j hj i hi hjk hij
      rw [A.neighbourhood_swap_last i k j, hsym 1 k i, hsym 0 j i,
        Φ.symmetric k j, Ψ.symmetric k j] at h
      exact h

end SingletonTransfer.Cherry.PairSystem
