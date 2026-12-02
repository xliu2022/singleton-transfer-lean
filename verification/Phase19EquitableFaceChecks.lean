module

public import SingletonTransfer.Regularity.EquitableFaceSplit

/-!
Applications of the uniform actual-face splitting theorem. The cutoff is
chosen before all vertex classes, polyads and edge sets. Both the hypergraph
and the one-face boundary cases retain actual quotient/remainder sizes.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.RandomSplit
open SingletonTransfer.Regularity.FacePartition

attribute [local instance] Classical.propDecidable

namespace Phase19EquitableFaceChecks

-- 1. The same class-order cutoff handles every 3-partite 3-graph and
-- every ambient polyad of density at least 1/8. Source error 1/100
-- permits two equitable cells of density d/2 and error 1/10.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (V : Fin 3 → Type) [∀ i, Fintype (V i)],
      (∀ i, Fintype.card (V i) ≤ n) →
      ∀ (e : Face 3 (Fin 3)) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
        (1 / 8 : ℝ) * (n : ℝ) ^ 3 ≤ Ω.card →
        ∀ d : ℝ, RegularOn E Ω (FaceTest 2 e) d (1 / 100) →
          d ∈ Set.Icc 0 1 →
          ∃ χ : E → Fin 2,
            (∀ c, (RandomSplit.cell E χ c).card = equitableTarget E.card 2 c) ∧
            (∀ c, RegularOn (RandomSplit.cell E χ c) Ω (FaceTest 2 e) (d / 2) (1 / 10)) := by
  obtain ⟨N, hN⟩ := exists_equitable_regular_face_split_bound.{0, 0}
    3 2 2 (Fin 3) (by decide) (by decide)
    (θ := 1 / 1000) (ρ := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e E Ω hEΩ hlarge d hreg hd
  obtain ⟨χ, hcells, _hcounts, hregular⟩ := hN n hn V hsize e E Ω hEΩ hlarge
    d (1 / 100) (1 / 10) hreg hd (by norm_num) (by norm_num) (by norm_num)
  exact ⟨χ, hcells, hregular⟩

-- 2. At k=1 the lower-degree exponent is constant. Three equitable
-- output cells are all nonempty when the actual source has at least 3 points.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (V : Fin 2 → Type) [∀ i, Fintype (V i)],
      (∀ i, Fintype.card (V i) ≤ n) →
      ∀ (e : Face 1 (Fin 2)) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
        (1 / 4 : ℝ) * (n : ℝ) ≤ Ω.card → 3 ≤ E.card →
        ∃ χ : E → Fin 3,
          (∀ c, (RandomSplit.cell E χ c).card = equitableTarget E.card 3 c) ∧
          (∀ c, (RandomSplit.cell E χ c).Nonempty) ∧
          (∀ c B, FaceTest 1 e B → B ⊆ Ω →
            |((RandomSplit.cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (3 : ℝ)| ≤
              (1 / 20 : ℝ) * Ω.card) := by
  obtain ⟨N, hN⟩ := exists_equitable_face_split_bound.{0, 0}
    1 3 1 (Fin 2) (by decide) (by decide)
    (θ := 1 / 100) (ρ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e E Ω hEΩ hlarge hcard
  obtain ⟨χ, hcells, hcounts⟩ := hN n hn V hsize e E Ω hEΩ
    (by simpa only [pow_one] using hlarge)
  refine ⟨χ, hcells, cells_nonempty_of_equitable_sizes χ (by decide) hcells hcard, ?_⟩
  intro c B hB hBΩ
  convert hcounts c B hB hBΩ using 1
  norm_num

end Phase19EquitableFaceChecks
