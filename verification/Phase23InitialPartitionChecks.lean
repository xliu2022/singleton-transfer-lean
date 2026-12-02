module

public import SingletonTransfer.Regularity.InitialCompleteHierarchy

/-! Focused checks for the actual host partition and empty-boundary convention. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase23InitialPartitionChecks

open ComplexPartition

-- The arbitrary two-colouring is retained blockwise, while a pinned core is
-- removed. The very same actual blocks carry an exact complete hierarchy.
example (f : Fin 32 → Fin 2) :
    ∃ P : InitialVertexPartition ({0, 1} : Finset (Fin 32)) f 8,
      1 ≤ P.count ∧ P.count ≤ 8 ∧ 2 ∣ P.retained.card ∧
      P.count * 8 + P.exceptional.card = 32 ∧ P.exceptional.card ≤ 16 ∧
      EquitableCells (P.completeHierarchy 3) ∧
      RegularCells (P.completeHierarchy 3) (fun _ => 2) (fun _ => 1 / 100) ∧
      Function.Injective P.vertexEmbedding := by
  have hex := exists_initialVertexPartition_bound 1 4 2 2 2
    (by decide) (by decide) (by decide) (Fin 32) (Fin 2)
    (by simp) (by norm_num [initialVertexThreshold])
    ({0, 1} : Finset (Fin 32)) (by norm_num) f
  norm_num only [Fintype.card_fin, initialBlockSize, Nat.reduceMul, Nat.reduceDiv] at hex
  obtain ⟨P, htlo, hthi, _, hret, _, _, _⟩ := hex
  refine ⟨P, htlo, hthi, hret, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [initialBlockSize] using P.count_mul_size_add_exceptional
  · simpa [initialBlockSize] using P.exceptional_bound
  · exact P.completeHierarchy_equitableCells 3
  · exact P.completeHierarchy_regularCells 3 (fun _ => 2) (fun _ => 1 / 100)
      (by intros; norm_num)
  · exact P.vertexEmbedding.injective

-- No nonemptiness assumption on vertex classes is hidden in the generic
-- complete hierarchy: regularity is required only on nonempty boundaries.
example : RegularCells (completeLabeling (fun _ : Fin 2 => Fin 0) 2)
    (fun _ => 1) (fun _ => 1 / 100) :=
  regularCells_completeLabeling _ _ _ _ (by intros; norm_num)

-- The later divisor may depend on the already chosen block-count bound.
example : ∃ K N₀ : ℕ, 0 < K ∧ 0 < N₀ ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X], N₀ ≤ Fintype.card X →
    ∀ f : X → Fin 2,
      ∃ P : InitialVertexPartition ∅ f
          (initialBlockSize (Fintype.card X) K (2 * K).factorial),
        (2 * K).factorial ∣ P.retained.card ∧
        (P.exceptional.card : ℝ) ≤ (1 / 4 : ℝ) * Fintype.card X := by
  obtain ⟨K, hK, _, _, hdivisor⟩ :=
    exists_initialVertexPartition_parameters_before_divisibility
      1 0 2 (ρ := 1 / 4) (by norm_num)
  obtain ⟨N₀, hN₀, _, hhost⟩ := hdivisor (2 * K).factorial (Nat.factorial_pos _)
  refine ⟨K, N₀, hK, hN₀, ?_⟩
  intro X _ _ hN f
  obtain ⟨P, _, _, _, hret, hdiscard, _, _, _⟩ :=
    hhost X (Fin 2) (by simp) hN ∅ (by simp) f
  exact ⟨P, hret, hdiscard⟩

end SingletonTransfer.Regularity.Phase23InitialPartitionChecks
