module

public import SingletonTransfer.Regularity.VertexRefinementClasses
public import SingletonTransfer.Regularity.InitialVertexPartitionBounds

/-!
# Uniform equal child classes preserving arbitrary parent colours

The parent-class bound, old colour bound, and discarded fraction determine
one bound for the number of child classes. The divisibility constant and
an arbitrary later order request indexed by the actual child count are
supplied afterwards. A finite maximum then chooses the host threshold.

Every parent is cut into equal monochromatic actual subsets. Different
children of the same parent remain jointly embedded, every parent has a
child, and exact retained/discarded counts accompany the fractional bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ParentBlocks

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {C : Type w} [Fintype C] {f : ∀ i, V i → C} {h : ℕ}

/-- The number of actual child classes is the sum of the parent block counts. -/
theorem card_index_eq_sum (P : ∀ i, InitialVertexPartition ∅ (f i) h) :
    Fintype.card (Index P) = ∑ i, (P i).count := by
  simp only [Index, Fintype.card_sigma, Fintype.card_fin]

/-- Each actual retained vertex is counted once by its unique child class. -/
theorem total_volume_identity (P : ∀ i, InitialVertexPartition ∅ (f i) h) :
    Fintype.card (Sigma (VertexClass P)) + (∑ i, (P i).exceptional.card) =
      Fintype.card (Sigma V) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  simp only [card_vertexClass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id]
  rw [card_index_eq_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (P i).count_mul_size_add_exceptional)

/-- A fixed child-count bound precedes arbitrary later class-size requests.
The later request need not be monotone, and is met at the actual child count.
All children have one common divisible positive size, and all old parents
retain at least one child. -/
theorem exists_uniform_parent_blocks
    (p b : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K T : ℕ, 0 < K ∧ 0 < T ∧
      ∀ (D : ℕ), 0 < D → ∀ order : ℕ → ℕ,
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∀ (I : Type u) [Fintype I], Fintype.card I ≤ p →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (C : Type w) [Fintype C], Fintype.card C ≤ b →
                ∀ f : ∀ i, V i → C,
                  ∃ P : ∀ i, InitialVertexPartition ∅ (f i) (initialBlockSize n K D),
                    (∀ i, 1 ≤ (P i).count ∧ (P i).count ≤ 2 * K) ∧
                    Fintype.card (Index P) ≤ T ∧
                    Function.Surjective (parent P) ∧
                    (∀ j, Fintype.card (VertexClass P j) = initialBlockSize n K D) ∧
                    0 < initialBlockSize n K D ∧
                    D ∣ initialBlockSize n K D ∧
                    order (Fintype.card (Index P)) ≤ initialBlockSize n K D ∧
                    Function.Injective (VertexRefinement.vertexMap
                      (parent P) (coordinateEmbedding P)) ∧
                    (∀ j x, f (parent P j) (coordinateEmbedding P j x) =
                      (P j.1).colour j.2) ∧
                    (∀ i, (VertexRefinement.parentVertices
                      (W := VertexClass P) (parent P) i).card +
                        (P i).exceptional.card = n) ∧
                    Fintype.card (Sigma (VertexClass P)) +
                      (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                    ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                      ρ * Fintype.card (Sigma V) := by
  obtain ⟨K, hK, hbudget, hKrho, _⟩ :=
    exists_initialVertexPartition_parameters_before_divisibility.{v, w} 1 0 b hρ
  let T := max 1 (p * (2 * K))
  refine ⟨K, T, hK, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), ?_⟩
  intro D hD order
  let M := (Finset.range (T + 1)).sup order
  let N := initialVertexThreshold K D M
  refine ⟨N, initialVertexThreshold_pos hK hD, ?_⟩
  intro n hn I instI hI V instV hsize C instC hC f
  have hKD : K * D ≤ n := by
    dsimp only [N, initialVertexThreshold] at hn
    nlinarith
  have hh := initialBlockSize_pos hK hD hKD
  let P := partitions f (initialBlockSize n K D) hh
  have hupper := mul_initialBlockSize_le n K D
  have hlower := le_two_mul_initialBlockSize hK hD hKD
  have hcounts (i : I) : 1 ≤ (P i).count ∧ (P i).count ≤ 2 * K := by
    constructor
    · apply (P i).min_count_le (K := K) (by simp) (by simpa only [hsize i] using hupper)
      omega
    · apply (P i).count_le_of_volume
      simpa only [hsize i] using hlower
  have hcount : Fintype.card (Index P) ≤ T := by
    calc
      _ = ∑ i, (P i).count := card_index_eq_sum P
      _ ≤ ∑ _i : I, 2 * K := Finset.sum_le_sum (fun i _ => (hcounts i).2)
      _ = Fintype.card I * (2 * K) := by simp
      _ ≤ p * (2 * K) := Nat.mul_le_mul_right _ hI
      _ ≤ T := Nat.le_max_right _ _
  have horder : order (Fintype.card (Index P)) ≤ M :=
    Finset.le_sup (f := order) (Finset.mem_range.mpr (Nat.lt_succ_of_le hcount))
  have hdiscard (i : I) : ((P i).exceptional.card : ℝ) ≤ ρ * Fintype.card (V i) :=
    (P i).exceptional_le_mul hK (by simp) hC
      (by simpa only [hsize i] using hupper) hKrho
  refine ⟨P, hcounts, hcount, ?_, card_vertexClass P, hh,
    initialBlockSize_dvd n K D,
    horder.trans (initialBlockSize_ge_core_bound hK hD hn),
    vertexMap_injective P, coordinate_colour P, ?_, total_volume_identity P, ?_⟩
  · intro i
    exact ⟨⟨i, ⟨0, (hcounts i).1⟩⟩, rfl⟩
  · intro i
    simpa only [hsize i] using parent_volume_identity P i
  · push_cast
    calc
      _ ≤ ∑ i, ρ * Fintype.card (V i) := Finset.sum_le_sum (fun i _ => hdiscard i)
      _ = _ := by rw [← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum]

end SingletonTransfer.Regularity.ParentBlocks
