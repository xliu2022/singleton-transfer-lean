module

public import SingletonTransfer.Cherry.K5Holes
public import SingletonTransfer.Cherry.K5PairFractions
public import SingletonTransfer.Cherry.K5ThreeSetMass
public import SingletonTransfer.Ramsey.FiniteSubset

/-! Simultaneous Ramsey homogeneity for intersections of finitely many
holes. The index bound is independent of the probability space and its law. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

open Finset WeightedKernel Palette

universe u v
attribute [local instance] Classical.propDecidable

namespace PairSet

variable {I : Type u} [DecidableEq I] {X : Type v}

def faceSet (Φ : PairSet I X) (p : Face 2 I) : Finset X :=
  Φ (PairSystem.pairEndpoints p).1 (PairSystem.pairEndpoints p).2

theorem faceSet_eq (Φ : PairSet I X) (p : Face 2 I) (i j : I)
    (hp : p.val = {i, j}) : Φ.faceSet p = Φ i j := by
  have hs := PairSystem.pairEndpoints_spec p
  have he : ({(PairSystem.pairEndpoints p).1, (PairSystem.pairEndpoints p).2} : Finset I) =
      {i, j} := hs.2.symm.trans hp
  have hi : (PairSystem.pairEndpoints p).1 = i ∨ (PairSystem.pairEndpoints p).1 = j := by
    simpa only [mem_insert, mem_singleton] using
      (show (PairSystem.pairEndpoints p).1 ∈ ({i, j} : Finset I) by rw [← he]; simp)
  have hj : (PairSystem.pairEndpoints p).2 = i ∨ (PairSystem.pairEndpoints p).2 = j := by
    simpa only [mem_insert, mem_singleton] using
      (show (PairSystem.pairEndpoints p).2 ∈ ({i, j} : Finset I) by rw [← he]; simp)
  unfold faceSet
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (hs.1 (hi.trans hj.symm)).elim
  · rw [hi, hj]
  · rw [hi, hj, Φ.symmetric j i]
  · exact (hs.1 (hi.trans hj.symm)).elim

end PairSet

namespace PairSystem

theorem exists_homogeneous_hole_pairs (r t : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (μ : X → ℝ) (ε : ℝ) (Φ : Fin r → PairSet I X) (J : Finset I),
      N ≤ J.card → ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        ∀ a b, Intersects μ K (Φ a) (Φ b) ε ∨ DisjointAt μ K (Φ a) (Φ b) ε := by
  obtain ⟨N, hN⟩ := Ramsey.exists_mono_subset 2 t (Fin r → Fin r → Bool)
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite μ ε Φ J hJ
  let C : Face 2 I → Fin r → Fin r → Bool := fun p a b =>
    decide (ε ≤ mass μ ((Φ a).faceSet p ∩ (Φ b).faceSet p))
  obtain ⟨K, hKJ, hKcard, c, hc⟩ := hN I J hJ C
  refine ⟨K, hKJ, hKcard, ?_⟩
  have hpair (a b : Fin r) (i j : I) (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) :
      decide (ε ≤ mass μ (Φ a i j ∩ Φ b i j)) = c a b := by
    let p : Face 2 I := ⟨{i, j}, by simp [hij]⟩
    have hp : p.val ⊆ K := by
      simp only [p, insert_subset_iff, singleton_subset_iff]
      exact ⟨hi, hj⟩
    have h := congrFun (congrFun (hc p hp) a) b
    change decide (ε ≤ mass μ ((Φ a).faceSet p ∩ (Φ b).faceSet p)) = c a b at h
    rw [(Φ a).faceSet_eq p i j rfl, (Φ b).faceSet_eq p i j rfl] at h
    exact h
  intro a b
  cases hcol : c a b with
  | false =>
    right
    intro i hi j hj hij
    have h := (hpair a b i j hi hj hij).trans hcol
    exact lt_of_not_ge (of_decide_eq_false h)
  | true =>
    left
    intro i hi j hj hij
    exact of_decide_eq_true ((hpair a b i j hi hj hij).trans hcol)

theorem exists_homogeneous_hole_pair (t : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (μ : X → ℝ) (ε : ℝ) (Φ Ψ : PairSet I X) (J : Finset I),
      N ≤ J.card → ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        (Intersects μ K Φ Ψ ε ∨ DisjointAt μ K Φ Ψ ε) := by
  obtain ⟨N, hN⟩ := exists_homogeneous_hole_pairs.{u, v} 2 t
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite μ ε Φ Ψ J hJ
  obtain ⟨K, hKJ, hKcard, h⟩ := hN I X μ ε ![Φ, Ψ] J hJ
  exact ⟨K, hKJ, hKcard, h 0 1⟩

variable {I : Type u} {X : Type v} [Fintype X]

omit [Fintype X] in
theorem HasWidth.intersects_self {μ : X → ℝ} {K : Finset I}
    {Φ : PairSet I X} {ε : ℝ} (h : HasWidth μ K Φ (1 / 3 + ε)) :
    Intersects μ K Φ Φ ε := by
  intro i hi j hj hij
  rw [Finset.inter_self]
  have hw := h i hi j hj hij
  linarith

omit [Fintype X] in
theorem intersects_or_disjoint_exclusive {μ : X → ℝ} {K : Finset I}
    {Φ Ψ : PairSet I X} {ε : ℝ} (hK : 2 ≤ K.card)
    (hi : Intersects μ K Φ Ψ ε) (hd : DisjointAt μ K Φ Ψ ε) : False := by
  obtain ⟨i, hiK, j, hjK, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  exact (not_lt_of_ge (hi i hiK j hjK hij)) (hd i hiK j hjK hij)

theorem three_wide_holes_have_intersecting_pair {μ : X → ℝ}
    (hμ : IsProbabilityWeight μ) {K : Finset I} {Φ Ψ Ω : PairSet I X} {ε : ℝ}
    (hK : 2 ≤ K.card) (hΦ : HasWidth μ K Φ (1 / 3 + ε))
    (hΨ : HasWidth μ K Ψ (1 / 3 + ε)) (hΩ : HasWidth μ K Ω (1 / 3 + ε))
    (hΦΨ : Intersects μ K Φ Ψ ε ∨ DisjointAt μ K Φ Ψ ε)
    (hΦΩ : Intersects μ K Φ Ω ε ∨ DisjointAt μ K Φ Ω ε)
    (hΨΩ : Intersects μ K Ψ Ω ε ∨ DisjointAt μ K Ψ Ω ε) :
    Intersects μ K Φ Ψ ε ∨ Intersects μ K Φ Ω ε ∨ Intersects μ K Ψ Ω ε := by
  rcases hΦΨ with h | hΦΨ
  · exact Or.inl h
  rcases hΦΩ with h | hΦΩ
  · exact Or.inr (Or.inl h)
  rcases hΨΩ with h | hΨΩ
  · exact Or.inr (Or.inr h)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  have h := K5Averaging.some_pair_of_three_wide_intersects hμ (Φ i j) (Ψ i j) (Ω i j)
    (hΦ i hi j hj hij) (hΨ i hi j hj hij) (hΩ i hi j hj hij)
  rcases h with h | h | h
  · exact False.elim ((not_lt_of_ge h) (hΦΨ i hi j hj hij))
  · exact False.elim ((not_lt_of_ge h) (hΦΩ i hi j hj hij))
  · exact False.elim ((not_lt_of_ge h) (hΨΩ i hi j hj hij))

end PairSystem
end SingletonTransfer.Cherry
