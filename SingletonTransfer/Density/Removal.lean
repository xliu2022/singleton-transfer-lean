module

public import SingletonTransfer.Hypergraph.PartiteRemovalTransfer

/-!
# Quantitative removal interfaces for actual finite hypergraphs

These propositions state genuine edge deletions and actual finite copy
counts. Their numerical parameters precede the host. The finite conversion
below takes a proved partite removal theorem to ordinary removal.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

open Regularity

/-- Removal for actual copies with each target vertex in its own host part. -/
def PartiteRemoval {k h : ℕ} (F : KGraph k (Fin h)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Σ _ : Fin h, Fin n),
      (∀ E ∈ G.edges, Crossing E) →
      ((partiteEmbeddingFunctions F G).card : ℝ) ≤ δ * (n : ℝ) ^ h →
      ∃ G₀ : KGraph k (Σ _ : Fin h, Fin n),
        G₀.edges ⊆ G.edges ∧ partiteEmbeddingFunctions F G₀ = ∅ ∧
          ((G.edges \ G₀.edges).card : ℝ) ≤ ε * (n : ℝ) ^ k

/-- Ordinary removal, counting all injective edge-preserving vertex functions. -/
def Removal {k h : ℕ} (F : KGraph k (Fin h)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      ((embeddingFunctions F G).card : ℝ) ≤ δ * (n : ℝ) ^ h →
      ∃ G₀ : KGraph k (Fin n),
        G₀.edges ⊆ G.edges ∧ ¬ Nonempty (Embedding F G₀) ∧
          ((G.edges \ G₀.edges).card : ℝ) ≤ ε * (n : ℝ) ^ k

/-- A genuine partite removal theorem gives ordinary removal by cloning
the original host into the prescribed parts and paying only collisions. -/
theorem removal_of_partiteRemoval {k h : ℕ} (F : KGraph k (Fin h))
    (hpartite : PartiteRemoval F) : Removal F := by
  intro ε hε
  obtain ⟨δ, hδ, N₀, hrun⟩ := hpartite ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((h.choose 2 : ℝ) / (δ / 2) + 1)
  refine ⟨δ / 2, half_pos hδ, max N₀ N₁, ?_⟩
  intro n hn G hG
  have hNn : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((Nat.le_max_right _ _).trans hn)
  have hnR : (0 : ℝ) < n := by
    have hratio : 0 ≤ (h.choose 2 : ℝ) / (δ / 2) :=
      div_nonneg (Nat.cast_nonneg _) (half_pos hδ).le
    linarith
  have hnpos : 0 < n := Nat.cast_pos.mp hnR
  have hcollision : (h.choose 2 : ℝ) / n ≤ δ / 2 := by
    apply (div_le_iff₀ hnR).mpr
    have hbound : (h.choose 2 : ℝ) / (δ / 2) ≤ n := by linarith
    have h := (div_le_iff₀ (half_pos hδ)).mp hbound
    simpa only [mul_comm] using h
  have hGnorm : ((embeddingFunctions F G).card : ℝ) / (n : ℝ) ^ h ≤ δ / 2 :=
    (div_le_iff₀ (pow_pos hnR h)).mpr hG
  have hpartiteNorm : ((partiteEmbeddingFunctions F (G.partiteClone (Fin h))).card : ℝ) /
      (n : ℝ) ^ h ≤ δ := by
    have h := card_partiteEmbeddingFunctions_clone_div_le F hnpos G
    simp only [Fintype.card_fin] at h
    linarith
  obtain ⟨H, _hHsub, hHfree, hdelete⟩ := hrun n ((Nat.le_max_left _ _).trans hn)
    (G.partiteClone (Fin h)) (fun E hE => partiteClone_crossing G E hE)
    ((div_le_iff₀ (pow_pos hnR h)).mp hpartiteNorm)
  refine ⟨G.pullPartiteDeletion H, pullPartiteDeletion_edges_subset G H,
    pullPartiteDeletion_free F G H hHfree, ?_⟩
  exact (Nat.cast_le.mpr (card_pullPartiteDeletion_removed_le G H)).trans hdelete

end SingletonTransfer.KGraph
