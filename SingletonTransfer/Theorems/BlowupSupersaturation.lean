module

public import SingletonTransfer.Weighted.DenseGridCounts
public import SingletonTransfer.Theorems.DenseCopies

/-! # Positive actual copy density survives every fixed complete blowup -/

@[expose] public section

namespace SingletonTransfer.KGraph

open WeightedKernel

variable {k h L n : ℕ}

theorem injectiveBoxes_subset_blowup_embeddings (F : KGraph k (Fin h))
    (G : KGraph k (Fin n)) (hL : 0 < L) :
    injectiveBoxes (embeddingFunctions F G) L ⊆ embeddingFunctions (F.blowup L) G := by
  intro x hx
  obtain ⟨hinj, hbox⟩ := mem_injectiveBoxes.mp hx
  exact (blowupEmbeddingOfTransversals F G hL x hinj
    (fun a => (mem_embeddingFunctions.mp (hbox a)).2)).mem_embeddingFunctions

/-- The output count is for the entire blowup vertex type, including all
clones of isolated vertices. -/
theorem exists_blowup_copy_density (F : KGraph k (Fin h)) (L : ℕ) (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
        δ * (n : ℝ) ^ h ≤ ((embeddingFunctions F G).card : ℝ) →
          ρ * (n : ℝ) ^ (h * L) ≤ ((embeddingFunctions (F.blowup L) G).card : ℝ) := by
  obtain ⟨ρ, hρ, N, hN, hcount⟩ := exists_dense_grid_count h L hδ
  refine ⟨ρ, hρ, N, hN, ?_⟩
  intro n hn G hG
  exact (hcount n hn (embeddingFunctions F G) hG).trans (by
    exact_mod_cast Finset.card_le_card (injectiveBoxes_subset_blowup_embeddings F G hL))

end SingletonTransfer.KGraph
