module

public import SingletonTransfer.Regularity.DiscardedVertexMass
public import SingletonTransfer.Regularity.HostCofacePartitionEnergy

/-!
# Actual discarded vertices under nested host embeddings

For C embedded in B embedded in A, the vertices omitted from A are the
disjoint union of the vertices omitted at the first step and the actual
image of those omitted at the second step. Exact cardinality therefore
telescopes across nested domains. Local discard budgets give a cumulative
budget in the original host, and the existing actual-edge counting lemma
turns that budget into a rank-times-discard bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

section TwoSteps

variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

/-- The exact original vertices omitted by an actual embedding. -/
def embeddingDiscard (ι : B ↪ A) : Finset A :=
  Finset.univ \ Finset.univ.image ι

@[simp] theorem mem_embeddingDiscard (ι : B ↪ A) (x : A) :
    x ∈ embeddingDiscard ι ↔ ¬ ∃ y, ι y = x := by
  simp only [embeddingDiscard, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image]

/-- Actual retained and discarded vertex counts add to the original order. -/
theorem card_embeddingDiscard_add_retained (ι : B ↪ A) :
    (embeddingDiscard ι).card + Fintype.card B = Fintype.card A := by
  rw [embeddingDiscard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Finset.card_univ]
  exact Nat.sub_add_cancel (Fintype.card_le_of_injective ι ι.injective)

variable {C : Type w} [Fintype C]

/-- The cumulative discarded set is an actual disjoint two-step union. -/
theorem embeddingDiscard_comp (ι : B ↪ A) (κ : C ↪ B) :
    embeddingDiscard (κ.trans ι) =
      embeddingDiscard ι ∪ (embeddingDiscard κ).image ι := by
  ext x
  simp only [mem_embeddingDiscard, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    by_cases hpre : ∃ y, ι y = x
    · obtain ⟨y, rfl⟩ := hpre
      right
      refine ⟨y, ?_, rfl⟩
      rintro ⟨z, hz⟩
      exact hx ⟨z, by change ι (κ z) = ι y; rw [hz]⟩
    · exact Or.inl hpre
  · rintro (hx | ⟨y, hy, hyx⟩) ⟨z, hz⟩
    · exact hx ⟨κ z, hz⟩
    · apply hy
      exact ⟨z, ι.injective (hz.trans hyx.symm)⟩

/-- A vertex lost at the first step cannot be the image of a later loss. -/
theorem disjoint_embeddingDiscard_image (ι : B ↪ A) (κ : C ↪ B) :
    Disjoint (embeddingDiscard ι) ((embeddingDiscard κ).image ι) := by
  apply Finset.disjoint_left.mpr
  intro x hx himage
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp himage
  exact (mem_embeddingDiscard ι x).mp hx ⟨y, hy⟩

/-- Cumulative original-host discard counts add exactly, with no ratio or
nonempty-host assumptions. -/
theorem card_embeddingDiscard_comp (ι : B ↪ A) (κ : C ↪ B) :
    (embeddingDiscard (κ.trans ι)).card =
      (embeddingDiscard ι).card + (embeddingDiscard κ).card := by
  rw [embeddingDiscard_comp, Finset.card_union_of_disjoint
    (disjoint_embeddingDiscard_image ι κ), Finset.card_image_of_injective _ ι.injective]

/-- Keep the exact two local ambient volumes before relaxing the budget. -/
theorem card_embeddingDiscard_comp_le_weighted (ι : B ↪ A) (κ : C ↪ B)
    {ρ σ : ℝ}
    (hfirst : ((embeddingDiscard ι).card : ℝ) ≤ ρ * Fintype.card A)
    (hsecond : ((embeddingDiscard κ).card : ℝ) ≤ σ * Fintype.card B) :
    ((embeddingDiscard (κ.trans ι)).card : ℝ) ≤
      ρ * Fintype.card A + σ * Fintype.card B := by
  rw [card_embeddingDiscard_comp, Nat.cast_add]
  exact add_le_add hfirst hsecond

/-- Local discard fractions add when both are measured in the original
host. The second host is an actual injected subset of that original host. -/
theorem card_embeddingDiscard_comp_le (ι : B ↪ A) (κ : C ↪ B)
    {ρ σ : ℝ} (hσ : 0 ≤ σ)
    (hfirst : ((embeddingDiscard ι).card : ℝ) ≤ ρ * Fintype.card A)
    (hsecond : ((embeddingDiscard κ).card : ℝ) ≤ σ * Fintype.card B) :
    ((embeddingDiscard (κ.trans ι)).card : ℝ) ≤ (ρ + σ) * Fintype.card A := by
  have hcard : (Fintype.card B : ℝ) ≤ Fintype.card A :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective ι ι.injective)
  calc
    _ ≤ ρ * Fintype.card A + σ * Fintype.card B :=
      card_embeddingDiscard_comp_le_weighted ι κ hfirst hsecond
    _ ≤ ρ * Fintype.card A + σ * Fintype.card A :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard hσ)
    _ = _ := by ring

/-- The same actual embeddings retain the corresponding original-host
vertex fraction. -/
theorem retained_card_comp_ge (ι : B ↪ A) (κ : C ↪ B)
    {ρ σ : ℝ} (hσ : 0 ≤ σ)
    (hfirst : ((embeddingDiscard ι).card : ℝ) ≤ ρ * Fintype.card A)
    (hsecond : ((embeddingDiscard κ).card : ℝ) ≤ σ * Fintype.card B) :
    (1 - (ρ + σ)) * Fintype.card A ≤ (Fintype.card C : ℝ) := by
  have hbudget := card_embeddingDiscard_comp_le ι κ hσ hfirst hsecond
  have hpartition : ((embeddingDiscard (κ.trans ι)).card : ℝ) +
      Fintype.card C = Fintype.card A := by
    exact_mod_cast card_embeddingDiscard_add_retained (κ.trans ι)
  linarith

/-- Actual unordered edges lost through either discard step have the
original-host factorial-normalized loss, with cumulative local fractions. -/
theorem normalized_edges_meeting_nestedDiscard_le
    (ι : B ↪ A) (κ : C ↪ B) {k : ℕ} (hk : 0 < k)
    (hN : 0 < Fintype.card A) (G : KGraph k A)
    {ρ σ : ℝ} (hσ : 0 ≤ σ)
    (hfirst : ((embeddingDiscard ι).card : ℝ) ≤ ρ * Fintype.card A)
    (hsecond : ((embeddingDiscard κ).card : ℝ) ≤ σ * Fintype.card B) :
    (k.factorial : ℝ) *
        (G.edges.filter fun E => ∃ v ∈ E, v ∈ embeddingDiscard (κ.trans ι)).card /
          (Fintype.card A : ℝ) ^ k ≤ (k : ℝ) * (ρ + σ) := by
  exact (normalized_card_edges_meeting_le hk hN G (embeddingDiscard (κ.trans ι))).trans
    (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
        (card_embeddingDiscard_comp_le ι κ hσ hfirst hsecond)) (Nat.cast_nonneg _))

/-- The lost edges have the same bound in the fixed original-host measure. -/
theorem mass_edges_meeting_nestedDiscard_le
    (ι : B ↪ A) (κ : C ↪ B) {k : ℕ} (hk : 0 < k)
    (hN : 0 < Fintype.card A) (G : KGraph k A)
    {ρ σ : ℝ} (hσ : 0 ≤ σ)
    (hfirst : ((embeddingDiscard ι).card : ℝ) ≤ ρ * Fintype.card A)
    (hsecond : ((embeddingDiscard κ).card : ℝ) ≤ σ * Fintype.card B) :
    mass (hostEdgeWeight k)
      (G.edges.filter fun E => ∃ v ∈ E, v ∈ embeddingDiscard (κ.trans ι)) ≤
        (k : ℝ) * (ρ + σ) := by
  let lost : KGraph k A :=
    { edges := G.edges.filter fun E => ∃ v ∈ E, v ∈ embeddingDiscard (κ.trans ι)
      uniform := fun E hE => G.uniform E (Finset.mem_filter.mp hE).1 }
  change mass (hostEdgeWeight k) lost.edges ≤ _
  rw [mass_hostEdgeWeight_graph]
  exact normalized_edges_meeting_nestedDiscard_le ι κ hk hN G hσ hfirst hsecond

end TwoSteps

section ActualChildren

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  {V : I → Type w} {W : J → Type z}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

/-- For actual parent/child vertex systems, the generic discarded set is
exactly the previously defined complement of the joint vertex image. -/
theorem embeddingDiscard_vertexMap (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hinj : Function.Injective (vertexMap τ ι)) :
    embeddingDiscard ⟨vertexMap τ ι, hinj⟩ = discardedVertices τ ι := by
  ext v
  rw [mem_embeddingDiscard, mem_discardedVertices]
  rfl

end ActualChildren

end SingletonTransfer.Regularity.VertexRefinement
