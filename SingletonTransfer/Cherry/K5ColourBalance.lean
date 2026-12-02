module

public import SingletonTransfer.Ramsey.FiniteSets
public import SingletonTransfer.Weighted.LawGrid
public import SingletonTransfer.Weighted.FiniteRounding

/-! A finite Ramsey selection makes the two actual colour fractions nearly constant. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

open WeightedKernel Palette

theorem exists_almost_constant_pair_fractions (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ β : Face 2 (Fin N) → ℝ,
      (∀ p, β p ∈ Set.Icc (0 : ℝ) 1) →
      ∃ f : Fin m ↪o Fin N, ∀ p q : Face 2 (Fin m),
        |β (Face.map f.toEmbedding p)-β (Face.map f.toEmbedding q)| < η := by
  obtain ⟨K, _, hK⟩ := exists_law_grid (A := Bool) hη
  obtain ⟨N, hN⟩ := Ramsey.exists_mono_faces 2 m (Bool → Fin (K+1))
  refine ⟨N, ?_⟩
  intro β hβ
  obtain ⟨f, c, hc⟩ := hN (fun p => lawGrid K (bernoulliWeight (β p)))
  refine ⟨f, ?_⟩
  intro p q
  have hdist := hK _ _ (isProbabilityWeight_bernoulli (hβ _))
    (isProbabilityWeight_bernoulli (hβ _)) ((hc p).trans (hc q).symm)
  have hpoint : |β (Face.map f.toEmbedding p)-β (Face.map f.toEmbedding q)| ≤
      lawDistance (bernoulliWeight (β (Face.map f.toEmbedding p)))
        (bernoulliWeight (β (Face.map f.toEmbedding q))) := by
    have h := Finset.single_le_sum
      (s := Finset.univ) (f := fun b : Bool =>
        |bernoulliWeight (β (Face.map f.toEmbedding p)) b -
          bernoulliWeight (β (Face.map f.toEmbedding q)) b|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ true)
    simpa only [bernoulliWeight, ite_true, lawDistance] using h
  exact hpoint.trans_lt hdist

theorem exists_pair_colour_upper_bounds (m : ℕ) (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ β : Face 2 (Fin N) → ℝ,
      (∀ p, β p ∈ Set.Icc (0 : ℝ) 1) →
      ∃ (f : Fin m ↪o Fin N) (blue red : ℝ) (c : Bool),
        0 < blue ∧ blue ≤ red ∧ blue+red < 1+3*ε ∧
        ∀ p : Face 2 (Fin m),
          (if c then β (Face.map f.toEmbedding p) else 1-β (Face.map f.toEmbedding p)) ≤ blue ∧
          (if c then 1-β (Face.map f.toEmbedding p) else β (Face.map f.toEmbedding p)) ≤ red := by
  obtain ⟨N, hN⟩ := exists_almost_constant_pair_fractions m hε
  refine ⟨N, ?_⟩
  intro β hβ
  obtain ⟨f, hf⟩ := hN β hβ
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (Finset.univ : Finset (Fin m)).card by simpa only [Finset.card_univ, Fintype.card_fin] using hm)
  let p : Face 2 (Fin m) := ⟨p₀, hp₀⟩
  let b := β (Face.map f.toEmbedding p)
  have hb0 : 0 ≤ b := (hβ _).1
  have hb1 : b ≤ 1 := (hβ _).2
  have hnear (q : Face 2 (Fin m)) :
      β (Face.map f.toEmbedding q) < b+ε ∧
      1-β (Face.map f.toEmbedding q) < 1-b+ε := by
    have h := abs_lt.mp (hf q p)
    dsimp only [b]
    constructor <;> linarith only [h.1, h.2]
  by_cases horder : b ≤ 1-b
  · refine ⟨f, b+ε, 1-b+ε, true, by linarith, by linarith, by linarith, ?_⟩
    intro q
    simpa only [ite_true] using ⟨(hnear q).1.le, (hnear q).2.le⟩
  · refine ⟨f, 1-b+ε, b+ε, false, by linarith, by linarith, by linarith, ?_⟩
    intro q
    simpa only [Bool.false_eq_true, ite_false] using ⟨(hnear q).2.le, (hnear q).1.le⟩

end SingletonTransfer.Cherry
