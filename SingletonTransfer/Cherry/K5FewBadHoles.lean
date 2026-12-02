module

public import SingletonTransfer.Cherry.K5HoleGrowth
public import SingletonTransfer.Cherry.K5TwoHoles

/-!
# Two disjoint holes with few bad cherries

Finite iteration of the proved growth alternative cannot increase the mass
of the union beyond one. All error and order budgets are chosen before the
underlying system. This gives the weighted form of Corollary 4.20.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel Palette

universe u v
attribute [local instance] Classical.propDecidable

theorem FewBadCherries.mono_error {I : Type u} {X : Type v} [Fintype X]
    {A : PairSystem I X} {μ : X → ℝ} {K : Finset I}
    {Φ Ψ : PairSet I X} {γ error error' : ℝ}
    (h : A.FewBadCherries μ K Φ Ψ γ error) (he : error ≤ error') :
    A.FewBadCherries μ K Φ Ψ γ error' :=
  fun i hi j hj k hk hij hik hjk => (h i hi j hj k hk hij hik hjk).trans he

theorem exists_iterated_hole_growth (s : ℕ) {error ε γ : ℝ}
    (herror : 0 < error) (hγ : 0 < γ) (hγε : γ ≤ ε) (t : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ error ∧ ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ : PairSet I X),
          N ≤ J.card → A.Wicked μ ε →
          A.Hole μ J Φ ν (1 / 3 + ε) → A.Hole μ J Ψ ν (1 / 3 + ε) →
          DisjointAt μ J Φ Ψ ε →
          ∃ K : Finset I, K ⊆ J ∧ t ≤ K.card ∧
            ∃ Φ' Ψ' : PairSet I X,
              A.Hole μ K Φ' error (1 / 3 + ε) ∧
              A.Hole μ K Ψ' error (1 / 3 + ε) ∧ DisjointAt μ K Φ' Ψ' ε ∧
              ((∀ i ∈ K, ∀ j ∈ K, i ≠ j →
                  mass μ (Φ i j ∪ Ψ i j) + (s : ℝ) * γ / 2 ≤
                    mass μ (Φ' i j ∪ Ψ' i j)) ∨
                A.FewBadCherries μ K Φ' Ψ' γ error) := by
  induction s generalizing error t with
  | zero =>
    refine ⟨error, herror, le_rfl, t, ?_⟩
    intro I instOrder X instFinite A μ hμ J Φ Ψ hJ hwicked hΦ hΨ hdis
    refine ⟨J, Subset.rfl, hJ, Φ, Ψ, hΦ, hΨ, hdis, Or.inl ?_⟩
    intro i hi j hj hij
    simp
  | succ s ih =>
    obtain ⟨ν₁, hν₁, hν₁error, N₁, hN₁⟩ :=
      exists_hole_growth.{u, v} herror hγ hγε t
    obtain ⟨ν, hν, hνν₁, N, hN⟩ := ih hν₁ (max t N₁)
    refine ⟨ν, hν, hνν₁.trans hν₁error, N, ?_⟩
    intro I instOrder X instFinite A μ hμ J Φ Ψ hJ hwicked hΦ hΨ hdis
    obtain ⟨J₁, hJ₁J, hJ₁card, Φ₁, Ψ₁, hΦ₁, hΨ₁, hdis₁, hgrowth₁ | hbad₁⟩ :=
      hN I X A μ hμ J Φ Ψ hJ hwicked hΦ hΨ hdis
    · obtain ⟨K, hKJ₁, hKcard, hgrowth₂ | hbad₂⟩ :=
        hN₁ I X A μ hμ J₁ Φ₁ Ψ₁ ((le_max_right _ _).trans hJ₁card)
          hwicked hΦ₁ hΨ₁ hdis₁
      · obtain ⟨Φ₂, Ψ₂, hΦ₂, hΨ₂, hdis₂, hgain⟩ := hgrowth₂
        refine ⟨K, hKJ₁.trans hJ₁J, hKcard, Φ₂, Ψ₂, hΦ₂, hΨ₂, hdis₂, Or.inl ?_⟩
        intro i hi j hj hij
        have h₁ := hgrowth₁ i (hKJ₁ hi) j (hKJ₁ hj) hij
        have h₂ := hgain i hi j hj hij
        calc
          _ = (mass μ (Φ i j ∪ Ψ i j) + (s : ℝ) * γ / 2) + γ / 2 := by
            push_cast
            ring
          _ ≤ mass μ (Φ₁ i j ∪ Ψ₁ i j) + γ / 2 := by linarith only [h₁]
          _ ≤ mass μ (Φ₂ i j ∪ Ψ₂ i j) := h₂
      · exact ⟨K, hKJ₁.trans hJ₁J, hKcard, Φ₁, Ψ₁,
          (hΦ₁.restrict hKJ₁).mono hν₁error le_rfl,
          (hΨ₁.restrict hKJ₁).mono hν₁error le_rfl,
          hdis₁.restrict hKJ₁, Or.inr hbad₂⟩
    · exact ⟨J₁, hJ₁J, (le_max_left _ _).trans hJ₁card, Φ₁, Ψ₁,
        hΦ₁.mono hν₁error le_rfl, hΨ₁.mono hν₁error le_rfl,
        hdis₁, Or.inr (hbad₁.mono_error hν₁error)⟩

theorem exists_two_holes_with_few_bad_cherries {error ε γ : ℝ}
    (herror : 0 < error) (hγ : 0 < γ) (hγε : γ ≤ ε) (t : ℕ) :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
      (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ J : Finset I, N ≤ J.card → A.Wicked μ ε →
      ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        ∃ Φ Ψ : PairSet I X,
          A.Hole μ K Φ error (1 / 3 + ε) ∧
          A.Hole μ K Ψ error (1 / 3 + ε) ∧ DisjointAt μ K Φ Ψ ε ∧
          A.FewBadCherries μ K Φ Ψ γ error := by
  have hε := hγ.trans_le hγε
  obtain ⟨s, hs⟩ := exists_nat_gt (2 / γ)
  have hgain : 1 < (s : ℝ) * γ / 2 := by
    have h := (div_lt_iff₀ hγ).mp hs
    linarith
  obtain ⟨ν, hν, _hνerror, M, hM⟩ :=
    exists_iterated_hole_growth.{u, v} s herror hγ hγε (max t 2)
  obtain ⟨N, hN⟩ := exists_two_disjoint_holes.{u, v} M hε hν
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ J hJ hwicked
  obtain ⟨J₁, hJ₁J, hJ₁card, Φ₀, Ψ₀, hΦ₀, hΨ₀, hdis₀⟩ :=
    hN I X A μ hμ J hJ hwicked
  obtain ⟨J₂, hJ₂J₁, hJ₂card, Φ, Ψ, hΦ, hΨ, hdis, hgrowth | hbad⟩ :=
    hM I X A μ hμ J₁ Φ₀ Ψ₀ (by omega) hwicked hΦ₀ hΨ₀ hdis₀
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
      (by omega : 1 < J₂.card)
    have hinc := hgrowth i hi j hj hij
    have hnonneg := mass_nonneg hμ.1 (Φ₀ i j ∪ Ψ₀ i j)
    have hmax := mass_le_one hμ (Φ i j ∪ Ψ i j)
    linarith
  · obtain ⟨K, hKJ₂, hKcard⟩ := exists_subset_card_eq
      ((le_max_left _ _).trans hJ₂card : t ≤ J₂.card)
    exact ⟨K, hKJ₂.trans (hJ₂J₁.trans hJ₁J), hKcard, Φ, Ψ,
      hΦ.restrict hKJ₂, hΨ.restrict hKJ₂, hdis.restrict hKJ₂, hbad.restrict hKJ₂⟩

end SingletonTransfer.Cherry.PairSystem
