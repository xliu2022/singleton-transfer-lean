module

public import SingletonTransfer.Palette.BlowupEmbeddings
public import SingletonTransfer.Weighted.DenseGridCounts

/-! Positive directed copy density survives every fixed complete blowup. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel

variable {k h L n : ℕ}

theorem injectiveBoxes_subset_blowup_embeddings (P : Palette k (Fin h))
    (Q : Palette k (Fin n)) (hP : P.Rainbow) (hL : 0 < L) :
    injectiveBoxes (embeddingFunctions P Q) L ⊆ embeddingFunctions (P.blowup L) Q := by
  intro x hx
  obtain ⟨hinj,hbox⟩ := mem_injectiveBoxes.mp hx
  exact (blowupEmbeddingOfTransversals P Q hP hL x hinj
    (fun a => (mem_embeddingFunctions.mp (hbox a)).2)).mem_embeddingFunctions

theorem exists_blowup_copy_density (P : Palette k (Fin h)) (hP : P.Rainbow)
    (L : ℕ) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ Q : Palette k (Fin n),
        δ*(n : ℝ)^h ≤ ((embeddingFunctions P Q).card : ℝ) →
          ρ*(n : ℝ)^(h*L) ≤ ((embeddingFunctions (P.blowup L) Q).card : ℝ) := by
  obtain ⟨ρ,hρ,N,hN,hcount⟩ := exists_dense_grid_count h L hδ
  refine ⟨ρ,hρ,N,hN,?_⟩
  intro n hn Q hQ
  exact (hcount n hn (embeddingFunctions P Q) hQ).trans (by
    exact_mod_cast Finset.card_le_card (injectiveBoxes_subset_blowup_embeddings P Q hP hL))

end SingletonTransfer.Palette
