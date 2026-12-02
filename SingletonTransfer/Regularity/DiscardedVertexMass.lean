module

public import SingletonTransfer.Regularity.ParentCollisionMass
public import SingletonTransfer.Regularity.UniformParentBlocks

/-!
# Actual edges lost at discarded vertices

The actual omitted vertices are the complement of the joint vertex image.
An unordered edge meeting that complement is charged through all its
orderings. The resulting loss is independent of parent collisions and
of subsequent source recolouring on retained crossing faces.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

section Tuples

variable {A : Type u} [Fintype A]

/-- Actual ordered tuples using at least one vertex in the discarded set. -/
def discardedVertexTuples (D : Finset A) (k : ℕ) : Finset (Fin k → A) :=
  Finset.univ.filter fun t => ∃ i, t i ∈ D

/-- A union bound over actual tuple coordinates, valid also at rank zero
and for an empty ambient vertex type. -/
theorem card_discardedVertexTuples_le (D : Finset A) (k : ℕ) :
    (discardedVertexTuples D k).card ≤
      k * D.card * Fintype.card A ^ (k - 1) := by
  classical
  have hcoord (i : Fin k) :
      (Finset.univ.filter fun t : Fin k → A => t i ∈ D).card =
        D.card * Fintype.card A ^ (k - 1) := by
    have hrest : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
      simpa only [Fintype.card_fin, Fintype.card_unique] using
        Fintype.card_subtype_compl (fun j : Fin k => j = i)
    calc
      _ = ∑ p : A × ({j : Fin k // j ≠ i} → A), if p.1 ∈ D then (1 : ℕ) else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Fintype.sum_equiv (Equiv.funSplitAt i A)
        intro t
        rfl
      _ = Fintype.card ({j : Fin k // j ≠ i} → A) * D.card := by
        rw [Fintype.sum_prod_type_right]
        simp
      _ = _ := by rw [Fintype.card_fun, hrest, Nat.mul_comm]
  have hunion : discardedVertexTuples D k =
      Finset.univ.biUnion (fun i : Fin k => Finset.univ.filter fun t : Fin k → A => t i ∈ D) := by
    ext t
    simp only [discardedVertexTuples, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
  rw [hunion]
  calc
    _ ≤ ∑ i : Fin k, (Finset.univ.filter fun t : Fin k → A => t i ∈ D).card :=
      Finset.card_biUnion_le
    _ = _ := by simp [hcoord, Nat.mul_assoc]

/-- Every deleted unordered edge contributes all its distinct orderings.
This charges actual removed edges rather than a face-index surrogate. -/
theorem factorial_mul_card_edges_meeting_le {k : ℕ} (G : KGraph k A) (D : Finset A) :
    k.factorial * (G.edges.filter fun E => ∃ v ∈ E, v ∈ D).card ≤
      k * D.card * Fintype.card A ^ (k - 1) := by
  classical
  let H : KGraph k A :=
    { edges := G.edges.filter fun E => ∃ v ∈ E, v ∈ D
      uniform := fun E hE => G.uniform E (Finset.mem_filter.mp hE).1 }
  have hsub : H.toPalette.tuples ⊆ discardedVertexTuples D k := by
    intro t ht
    have hm := (Finset.mem_filter.mp (KGraph.mem_toPalette.mp ht)).2
    obtain ⟨v, hv, hD⟩ := hm
    obtain ⟨i, rfl⟩ := KGraph.mem_tupleEdge.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hD⟩⟩
  have hcount : k.factorial * H.edges.card ≤ (discardedVertexTuples D k).card := by
    rw [← KGraph.card_toPalette]
    exact Finset.card_le_card hsub
  exact hcount.trans (card_discardedVertexTuples_le D k)

/-- The normalized loss of actual unordered edges is at most the rank
times the discarded fraction of the original vertex union. -/
theorem normalized_card_edges_meeting_le {k : ℕ} (hk : 0 < k)
    (hN : 0 < Fintype.card A) (G : KGraph k A) (D : Finset A) :
    (k.factorial : ℝ) * (G.edges.filter fun E => ∃ v ∈ E, v ∈ D).card /
        (Fintype.card A : ℝ) ^ k ≤ (k : ℝ) * ((D.card : ℝ) / Fintype.card A) := by
  have hcount : (k.factorial : ℝ) * (G.edges.filter fun E => ∃ v ∈ E, v ∈ D).card ≤
      (k : ℝ) * D.card * (Fintype.card A : ℝ) ^ (k - 1) := by
    exact_mod_cast factorial_mul_card_edges_meeting_le G D
  have hN' : (Fintype.card A : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have hpow : (Fintype.card A : ℝ) ^ k =
      (Fintype.card A : ℝ) ^ (k - 1) * Fintype.card A := by
    calc
      _ = (Fintype.card A : ℝ) ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = _ := pow_succ _ _
  calc
    _ ≤ ((k : ℝ) * D.card * (Fintype.card A : ℝ) ^ (k - 1)) /
        (Fintype.card A : ℝ) ^ k :=
      div_le_div_of_nonneg_right hcount (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by
      rw [hpow]
      field_simp

end Tuples

section ActualImage

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  {V : I → Type w} {W : J → Type z}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

/-- Precisely the old vertices omitted by the actual joint child embedding. -/
def discardedVertices (τ : J → I) (ι : ∀ j, W j ↪ V (τ j)) : Finset (Sigma V) :=
  Finset.univ \ Finset.univ.image (vertexMap τ ι)

@[simp] theorem mem_discardedVertices (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (v : Sigma V) : v ∈ discardedVertices τ ι ↔ ¬ ∃ w, vertexMap τ ι w = v := by
  simp only [discardedVertices, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image]

/-- Joint injectivity gives the exact retained-plus-discarded vertex count. -/
theorem card_discardedVertices_add_retained (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) :
    (discardedVertices τ ι).card + Fintype.card (Sigma W) = Fintype.card (Sigma V) := by
  rw [discardedVertices, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ hι, Finset.card_univ, Finset.card_univ]
  exact Nat.sub_add_cancel (Fintype.card_le_of_injective _ hι)

end ActualImage

end SingletonTransfer.Regularity.VertexRefinement

namespace SingletonTransfer.Regularity.ParentBlocks

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {C : Type w} [Fintype C] {f : ∀ i, V i → C} {h : ℕ}

/-- The unary partition's exceptional budget counts exactly the omitted
vertices of its genuine joint embedding. -/
theorem card_discardedVertices (P : ∀ i, InitialVertexPartition ∅ (f i) h) :
    (VertexRefinement.discardedVertices (parent P) (coordinateEmbedding P)).card =
      ∑ i, (P i).exceptional.card := by
  have hactual := VertexRefinement.card_discardedVertices_add_retained
    (parent P) (coordinateEmbedding P) (vertexMap_injective P)
  have hpartition := total_volume_identity P
  omega

/-- An actual unary discard budget gives the same normalized edge-loss
budget in the original host, independently of retained-face recolouring. -/
theorem normalized_card_edges_meeting_discarded_le
    (P : ∀ i, InitialVertexPartition ∅ (f i) h) {k : ℕ} (hk : 0 < k)
    (hN : 0 < Fintype.card (Sigma V)) (G : KGraph k (Sigma V))
    {ρ : ℝ} (hdiscard : ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
      ρ * Fintype.card (Sigma V)) :
    (k.factorial : ℝ) * (G.edges.filter fun E => ∃ v ∈ E,
      v ∈ VertexRefinement.discardedVertices (parent P) (coordinateEmbedding P)).card /
        (Fintype.card (Sigma V) : ℝ) ^ k ≤ (k : ℝ) * ρ := by
  calc
    _ ≤ (k : ℝ) *
        (((VertexRefinement.discardedVertices (parent P) (coordinateEmbedding P)).card : ℝ) /
          Fintype.card (Sigma V)) := by
      convert VertexRefinement.normalized_card_edges_meeting_le hk hN G
        (VertexRefinement.discardedVertices (parent P) (coordinateEmbedding P)) using 1
      congr
    _ = (k : ℝ) * (((∑ i, (P i).exceptional.card : ℕ) : ℝ) / Fintype.card (Sigma V)) := by
      rw [card_discardedVertices P]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr hdiscard) (Nat.cast_nonneg _)

end SingletonTransfer.Regularity.ParentBlocks
