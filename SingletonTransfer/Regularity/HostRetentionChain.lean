module

public import SingletonTransfer.Regularity.NestedHostRetention

/-!
# Finite-prefix retention for actual changing host types

The vertex type may change at every step. The actual step embeddings are
composed into an injection into the original host. Its discarded vertices
have an exact telescoping count, and actual per-step discard fractions
give an additive original-host budget for every finite prefix. The step
embeddings and their local budgets remain explicit inputs; this module
does not construct the geometric steps themselves.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel

universe u

attribute [local instance] Classical.propDecidable

variable {X : ℕ → Type u}

/-- Compose the actual retained-vertex embeddings into the original host. -/
def retainedHostEmbedding (step : ∀ i, X (i + 1) ↪ X i) : ∀ n, X n ↪ X 0
  | 0 => Function.Embedding.refl _
  | n + 1 => (step n).trans (retainedHostEmbedding step n)

@[simp] theorem retainedHostEmbedding_zero (step : ∀ i, X (i + 1) ↪ X i) :
    retainedHostEmbedding step 0 = Function.Embedding.refl _ := rfl

@[simp] theorem retainedHostEmbedding_succ (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) :
    retainedHostEmbedding step (n + 1) = (step n).trans (retainedHostEmbedding step n) := rfl

variable [∀ i, Fintype (X i)]

/-- Initially the original host has no discarded vertices. -/
theorem embeddingDiscard_retainedHostEmbedding_zero (step : ∀ i, X (i + 1) ↪ X i) :
    embeddingDiscard (retainedHostEmbedding step 0) = ∅ := by
  ext x
  constructor
  · intro hx
    exact False.elim ((mem_embeddingDiscard _ x).mp hx ⟨x, rfl⟩)
  · intro hx
    exact False.elim (Finset.notMem_empty x hx)

/-- The actual original-host discarded set grows by the actual image of
the next step's local discarded set. -/
theorem embeddingDiscard_retainedHostEmbedding_succ
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) :
    embeddingDiscard (retainedHostEmbedding step (n + 1)) =
      embeddingDiscard (retainedHostEmbedding step n) ∪
        (embeddingDiscard (step n)).image (retainedHostEmbedding step n) :=
  embeddingDiscard_comp (retainedHostEmbedding step n) (step n)

/-- No earlier discarded original vertex can be charged again at a later
actual step. -/
theorem disjoint_retainedHostEmbedding_discard
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) :
    Disjoint (embeddingDiscard (retainedHostEmbedding step n))
      ((embeddingDiscard (step n)).image (retainedHostEmbedding step n)) :=
  disjoint_embeddingDiscard_image (retainedHostEmbedding step n) (step n)

/-- Exact telescoping of actual discarded-vertex counts over a finite
prefix, allowing all host types and their cardinalities to vary. -/
theorem card_embeddingDiscard_retainedHostEmbedding
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) :
    (embeddingDiscard (retainedHostEmbedding step n)).card =
      ∑ i ∈ Finset.range n, (embeddingDiscard (step i)).card := by
  induction n with
  | zero =>
      rw [embeddingDiscard_retainedHostEmbedding_zero, Finset.card_empty,
        Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
      rw [retainedHostEmbedding_succ, card_embeddingDiscard_comp, ih, Finset.sum_range_succ]

/-- Actual local discard budgets sum in the original host without any
extra factor for the number or sizes of the intermediate host systems. -/
theorem card_embeddingDiscard_retainedHostEmbedding_le
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i ∈ Finset.range n, 0 ≤ ε i)
    (hstep : ∀ i ∈ Finset.range n,
      ((embeddingDiscard (step i)).card : ℝ) ≤ ε i * Fintype.card (X i)) :
    ((embeddingDiscard (retainedHostEmbedding step n)).card : ℝ) ≤
      (∑ i ∈ Finset.range n, ε i) * Fintype.card (X 0) := by
  rw [card_embeddingDiscard_retainedHostEmbedding, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  refine (hstep i hi).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Fintype.card_le_of_injective
      (retainedHostEmbedding step i) (retainedHostEmbedding step i).injective)) (hε i hi)

/-- The actual retained type has the original-host cumulative lower bound. -/
theorem retainedHost_card_ge
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i ∈ Finset.range n, 0 ≤ ε i)
    (hstep : ∀ i ∈ Finset.range n,
      ((embeddingDiscard (step i)).card : ℝ) ≤ ε i * Fintype.card (X i)) :
    (1 - ∑ i ∈ Finset.range n, ε i) * Fintype.card (X 0) ≤
      (Fintype.card (X n) : ℝ) := by
  have hbudget := card_embeddingDiscard_retainedHostEmbedding_le step n ε hε hstep
  have hpartition : ((embeddingDiscard (retainedHostEmbedding step n)).card : ℝ) +
      Fintype.card (X n) = Fintype.card (X 0) := by
    exact_mod_cast card_embeddingDiscard_add_retained (retainedHostEmbedding step n)
  linarith

/-- A cumulative budget below one preserves an actual nonempty host. -/
theorem retainedHost_card_pos
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i ∈ Finset.range n, 0 ≤ ε i)
    (hstep : ∀ i ∈ Finset.range n,
      ((embeddingDiscard (step i)).card : ℝ) ≤ ε i * Fintype.card (X i))
    (hN : 0 < Fintype.card (X 0)) (hsum : (∑ i ∈ Finset.range n, ε i) < 1) :
    0 < Fintype.card (X n) := by
  have hpos : (0 : ℝ) < (Fintype.card (X n) : ℝ) :=
    (mul_pos (sub_pos.mpr hsum) (Nat.cast_pos.mpr hN)).trans_le
      (retainedHost_card_ge step n ε hε hstep)
  exact_mod_cast hpos

/-- The actual original edges meeting any discarded vertex have at most
rank times the cumulative local-discard fraction as normalized loss. -/
theorem normalized_edges_meeting_retainedHostDiscard_le
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i ∈ Finset.range n, 0 ≤ ε i)
    (hstep : ∀ i ∈ Finset.range n,
      ((embeddingDiscard (step i)).card : ℝ) ≤ ε i * Fintype.card (X i))
    {k : ℕ} (hk : 0 < k) (hN : 0 < Fintype.card (X 0)) (G : KGraph k (X 0)) :
    (k.factorial : ℝ) *
        (G.edges.filter fun E => ∃ v ∈ E,
          v ∈ embeddingDiscard (retainedHostEmbedding step n)).card /
            (Fintype.card (X 0) : ℝ) ^ k ≤ (k : ℝ) * ∑ i ∈ Finset.range n, ε i := by
  exact (normalized_card_edges_meeting_le hk hN G
    (embeddingDiscard (retainedHostEmbedding step n))).trans
    (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
        (card_embeddingDiscard_retainedHostEmbedding_le step n ε hε hstep)) (Nat.cast_nonneg _))

/-- The same finite-prefix loss bound in the fixed original-host measure. -/
theorem mass_edges_meeting_retainedHostDiscard_le
    (step : ∀ i, X (i + 1) ↪ X i) (n : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i ∈ Finset.range n, 0 ≤ ε i)
    (hstep : ∀ i ∈ Finset.range n,
      ((embeddingDiscard (step i)).card : ℝ) ≤ ε i * Fintype.card (X i))
    {k : ℕ} (hk : 0 < k) (hN : 0 < Fintype.card (X 0)) (G : KGraph k (X 0)) :
    mass (hostEdgeWeight k) (G.edges.filter fun E => ∃ v ∈ E,
      v ∈ embeddingDiscard (retainedHostEmbedding step n)) ≤
        (k : ℝ) * ∑ i ∈ Finset.range n, ε i := by
  let lost : KGraph k (X 0) :=
    { edges := G.edges.filter fun E => ∃ v ∈ E,
        v ∈ embeddingDiscard (retainedHostEmbedding step n)
      uniform := fun E hE => G.uniform E (Finset.mem_filter.mp hE).1 }
  change mass (hostEdgeWeight k) lost.edges ≤ _
  rw [mass_hostEdgeWeight_graph]
  exact normalized_edges_meeting_retainedHostDiscard_le step n ε hε hstep hk hN G

end SingletonTransfer.Regularity.VertexRefinement
