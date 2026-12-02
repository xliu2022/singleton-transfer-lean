module

public import SingletonTransfer.Palette.CoordinateDegreeWeights
public import SingletonTransfer.Weighted.FiniteMarkov

/-!
# Actual coordinate-degree losses from tuple deletions

The mean loss at each fixed position is exactly the deleted tuple mass.
Markov's inequality therefore removes only a controlled color mass while
making every surviving coordinate loss uniformly small.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

/-- The relation of tuples actually deleted from `P`. -/
def deletionPalette (P Q : Palette k V) : Palette k V := ⟨P.tuples \ Q.tuples⟩

omit [Fintype V] in
theorem conditionalDegree_mono_tuples {P Q : Palette k V}
    (hPQ : P.tuples ⊆ Q.tuples) {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (s : Fin k) (x : V) : conditionalDegree P μ s x ≤ conditionalDegree Q μ s x := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg hPQ
  intro t _ _
  split
  · exact Finset.prod_nonneg fun i _ => hμ (t i)
  · exact le_rfl

omit [Fintype V] in
theorem conditionalDegree_deletion (P Q : Palette k V) (hPQ : Q.tuples ⊆ P.tuples)
    (μ : V → ℝ) (s : Fin k) (x : V) :
    conditionalDegree (deletionPalette P Q) μ s x =
      conditionalDegree P μ s x - conditionalDegree Q μ s x := by
  classical
  apply eq_sub_of_add_eq
  exact Finset.sum_sdiff (f := fun t : Fin k → V =>
    if t s = x then ∏ i ∈ Finset.univ.erase s, μ (t i) else (0 : ℝ)) hPQ

/-- Integrating a single coordinate degree counts each tuple once. -/
theorem mean_conditionalDegree (P : Palette k V) (μ : V → ℝ) (s : Fin k) :
    mean μ (conditionalDegree P μ s) = weightedValue P μ := by
  classical
  simp only [mean, conditionalDegree, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  change (∑ t ∈ P.tuples, ∑ x,
    if t s = x then μ x * ∏ i ∈ Finset.univ.erase s, μ (t i) else 0) = _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.mul_prod_erase Finset.univ (fun i : Fin k => μ (t i)) (Finset.mem_univ s)

theorem mean_deletionDegree_eq_mass (P Q : Palette k V) (μ : V → ℝ) (s : Fin k) :
    mean μ (conditionalDegree (deletionPalette P Q) μ s) =
      mass (piWeight (fun _ : Fin k => μ)) (P.tuples \ Q.tuples) := by
  rw [mean_conditionalDegree]
  rfl

/-- One common surviving color set controls the loss at every position. -/
theorem exists_small_coordinate_loss_set (P Q : Palette k V)
    (hPQ : Q.tuples ⊆ P.tuples) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    {ε τ : ℝ} (hτ : 0 < τ)
    (hcost : mass (piWeight (fun _ : Fin k => μ)) (P.tuples \ Q.tuples) ≤ ε) :
    ∃ C : Finset V, mass μ Cᶜ ≤ (k : ℝ) * ε / τ ∧
      ∀ s : Fin k, ∀ x ∈ C,
        conditionalDegree P μ s x - τ ≤ conditionalDegree Q μ s x := by
  classical
  let B (s : Fin k) := Finset.univ.filter fun x =>
    τ < conditionalDegree (deletionPalette P Q) μ s x
  let bad := Finset.univ.biUnion B
  have hB (s : Fin k) : mass μ (B s) ≤ ε / τ := by
    have h := mass_superlevel_le_mean_div hμ.1
      (fun x => conditionalDegree_nonneg (deletionPalette P Q) hμ.1 s x) hτ
    rw [mean_deletionDegree_eq_mass] at h
    exact h.trans (div_le_div_of_nonneg_right hcost hτ.le)
  have hbad : mass μ bad ≤ (k : ℝ) * ε / τ := by
    calc
      _ ≤ ∑ s : Fin k, mass μ (B s) := mass_biUnion_le hμ.1 _ B
      _ ≤ ∑ _s : Fin k, ε / τ := Finset.sum_le_sum fun s _ => hB s
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨badᶜ, ?_, ?_⟩
  · simpa only [compl_compl] using hbad
  · intro s x hx
    have hnot : x ∉ B s := by
      intro h
      exact (Finset.mem_compl.mp hx) (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, h⟩)
    have hle : conditionalDegree (deletionPalette P Q) μ s x ≤ τ := by
      apply le_of_not_gt
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [conditionalDegree_deletion P Q hPQ] at hle
    linarith only [hle]

end SingletonTransfer.Palette
