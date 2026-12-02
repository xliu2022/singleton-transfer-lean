module

public import SingletonTransfer.Cherry.K5HoleUnion
public import SingletonTransfer.Cherry.K5HoleClasses

/-! A third wide hole can be merged into one of two disjoint holes while
preserving their disjointness. This is the weighted form of Corollary 4.14. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel Palette

universe u v
attribute [local instance] Classical.propDecidable

theorem HasWidth.intersects_union_left {I : Type u} {X : Type v}
    {μ : X → ℝ} {K : Finset I} {Φ : PairSet I X} {ε : ℝ}
    (h : HasWidth μ K Φ (1 / 3 + ε)) (Ω : PairSet I X) :
    Intersects μ K Φ (Φ ∪ Ω) ε := by
  intro i hi j hj hij
  simp only [PairSet.union_apply]
  have he : Φ i j ∩ (Φ i j ∪ Ω i j) = Φ i j := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [he]
  have hw := h i hi j hj hij
  linarith

theorem exists_disjoint_union_alternative {error ε : ℝ}
    (herror : 0 < error) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ t : ℕ, ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ Ω : PairSet I X),
          N ≤ J.card → A.Wicked μ ε →
          A.Hole μ J Φ ν (1 / 3 + ε) → A.Hole μ J Ψ ν (1 / 3 + ε) →
          A.Hole μ J Ω ν (1 / 3 + ε) → DisjointAt μ J Φ Ψ ε →
          ∃ K : Finset I, K ⊆ J ∧ t ≤ K.card ∧
            ((A.Hole μ K (Φ ∪ Ω) error (1 / 3 + ε) ∧
              DisjointAt μ K (Φ ∪ Ω) Ψ ε) ∨
             (A.Hole μ K (Ψ ∪ Ω) error (1 / 3 + ε) ∧
              DisjointAt μ K (Ψ ∪ Ω) Φ ε)) := by
  obtain ⟨classError, hclassError, hclasses⟩ := exists_two_hole_classes.{u, v} hε
  let target := min error classError
  have htarget : 0 < target := lt_min herror hclassError
  obtain ⟨unionError, hunionError, hunions⟩ := exists_hole_union.{u, v} htarget hε
  let ν := min unionError target
  have hν : 0 < ν := lt_min hunionError htarget
  have hνunion : ν ≤ unionError := min_le_left _ _
  have hνclass : ν ≤ classError := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ν, hν, ?_⟩
  intro t
  obtain ⟨M, hM⟩ := hclasses 3 (max 2 t)
  obtain ⟨L, hL⟩ := hunions M
  obtain ⟨N, hN⟩ := hclasses 3 (max 2 L)
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ J Φ Ψ Ω hJ hwicked hΦ hΨ hΩ hdis
  have hfirst (a : Fin 3) : A.Hole μ J (![Φ, Ψ, Ω] a) classError (1 / 3 + ε) := by
    fin_cases a
    · exact hΦ.mono hνclass le_rfl
    · exact hΨ.mono hνclass le_rfl
    · exact hΩ.mono hνclass le_rfl
  obtain ⟨J₁, hJ₁J, hJ₁card, colour, hcolour⟩ :=
    hN I X A μ hμ J ![Φ, Ψ, Ω] hJ hwicked hfirst
  have hJ₁L : L ≤ J₁.card := (le_max_right _ _).trans hJ₁card
  have h01 : colour 0 ≠ colour 1 := (hcolour 0 1).2.mpr (hdis.restrict hJ₁J)
  have hchoice : colour 0 = colour 2 ∨ colour 1 = colour 2 := by
    have h0 := (colour 0).isLt
    have h1 := (colour 1).isLt
    have h2 := (colour 2).isLt
    have hn : (colour 0).val ≠ (colour 1).val := fun he => h01 (Fin.ext he)
    by_cases h02 : (colour 0).val = (colour 2).val
    · exact Or.inl (Fin.ext h02)
    · exact Or.inr (Fin.ext (by omega))
  have hstep (P Q : PairSet I X)
      (hP : A.Hole μ J₁ P ν (1 / 3 + ε))
      (hQ : A.Hole μ J₁ Q ν (1 / 3 + ε))
      (hPQ : DisjointAt μ J₁ P Q ε)
      (hPΩ : Intersects μ J₁ P Ω ε) :
      ∃ K : Finset I, K ⊆ J₁ ∧ t ≤ K.card ∧
        A.Hole μ K (P ∪ Ω) error (1 / 3 + ε) ∧
        DisjointAt μ K (P ∪ Ω) Q ε := by
    obtain ⟨J₂, hJ₂J₁, hJ₂card, hPU⟩ := hL I X A μ hμ J₁ P Ω hJ₁L hwicked
      (hP.mono hνunion le_rfl) ((hΩ.restrict hJ₁J).mono hνunion le_rfl) hPΩ
    have hsecond (a : Fin 3) :
        A.Hole μ J₂ (![P, P ∪ Ω, Q] a) classError (1 / 3 + ε) := by
      fin_cases a
      · exact (hP.restrict hJ₂J₁).mono hνclass le_rfl
      · exact hPU.mono (min_le_right _ _) le_rfl
      · exact (hQ.restrict hJ₂J₁).mono hνclass le_rfl
    obtain ⟨K, hKJ₂, hKcard, labels, hlabels⟩ :=
      hM I X A μ hμ J₂ ![P, P ∪ Ω, Q] hJ₂card hwicked hsecond
    have hKJ₁ := hKJ₂.trans hJ₂J₁
    have hsame : labels 0 = labels 1 := (hlabels 0 1).1.mpr
      ((hP.1.restrict hKJ₁).intersects_union_left Ω)
    have hdifferent : labels 0 ≠ labels 2 := (hlabels 0 2).2.mpr
      (hPQ.restrict hKJ₁)
    have hnewDifferent : labels 1 ≠ labels 2 :=
      fun he => hdifferent (hsame.trans he)
    exact ⟨K, hKJ₁, (le_max_right _ _).trans hKcard,
      (hPU.restrict hKJ₂).mono (min_le_left _ _) le_rfl,
      (hlabels 1 2).2.mp hnewDifferent⟩
  rcases hchoice with h02 | h12
  · obtain ⟨K, hKJ₁, hKcard, hKU, hKD⟩ := hstep Φ Ψ
      (hΦ.restrict hJ₁J) (hΨ.restrict hJ₁J) (hdis.restrict hJ₁J)
      ((hcolour 0 2).1.mp h02)
    exact ⟨K, hKJ₁.trans hJ₁J, hKcard, Or.inl ⟨hKU, hKD⟩⟩
  · obtain ⟨K, hKJ₁, hKcard, hKU, hKD⟩ := hstep Ψ Φ
      (hΨ.restrict hJ₁J) (hΦ.restrict hJ₁J) (hdis.restrict hJ₁J).symm
      ((hcolour 1 2).1.mp h12)
    exact ⟨K, hKJ₁.trans hJ₁J, hKcard, Or.inr ⟨hKU, hKD⟩⟩

end SingletonTransfer.Cherry.PairSystem
