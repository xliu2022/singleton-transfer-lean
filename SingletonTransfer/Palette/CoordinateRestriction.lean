module

public import SingletonTransfer.Palette.UniformCoordinateSections
public import SingletonTransfer.Weighted.UniformRestriction

/-!
# Minimum coordinate degree after restricting the color set

Restricting a ternary palette to an actual nonempty subset of colors costs
at most three times the omitted proportion in every surviving section.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel Reduced.Sampling

attribute [local instance] Classical.propDecidable

variable {M s : ℕ}

theorem conditionalDegree_uniform_clone_lower (P : Palette 3 (Fin M))
    (hM : 0 < M) (hs : 0 < s) (σ : Fin s ↪ Fin M) {ρ : ℝ}
    (hsize : (M : ℝ) - (s : ℝ) ≤ ρ * (M : ℝ)) (i : Fin 3) (a : Fin s) :
    conditionalDegree P (uniformWeight (Fin M)) i (σ a) - 3 * ρ ≤
      conditionalDegree (P.clone σ) (uniformWeight (Fin s)) i a := by
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero s := ⟨hs.ne'⟩
  have h := coordinateMean_uniform_le_restriction (fun _ : Fin 3 => σ)
    (indicator P.tuples) (fun x => by
      simp only [indicator]
      split <;> norm_num)
    (fun _ => ρ) (fun _ => by simpa only [Fintype.card_fin] using hsize) i a
  have hleft : coordinateMean (fun _ : Fin 3 => uniformWeight (Fin M))
      (indicator P.tuples) i (σ a) =
      conditionalDegree P (uniformWeight (Fin M)) i (σ a) := by
    rw [conditionalDegree_eq_sample_update P isProbabilityWeight_uniformWeight]
    simp only [coordinateMean, mean, piWeight, indicator]
    apply Finset.sum_congr rfl
    intro x _
    congr 2
  have hright : coordinateMean (fun _ : Fin 3 => uniformWeight (Fin s))
      (fun y => indicator P.tuples (fun j => σ (y j))) i a =
      conditionalDegree (P.clone σ) (uniformWeight (Fin s)) i a := by
    rw [conditionalDegree_eq_sample_update _ isProbabilityWeight_uniformWeight]
    simp only [coordinateMean, mean, piWeight, indicator, mem_clone]
    apply Finset.sum_congr rfl
    intro x _
    congr 2
  rw [hleft, hright] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linarith only [h]

theorem coordinateDegreeAtLeast_uniform_clone (P : Palette 3 (Fin M))
    (hM : 0 < M) (hs : 0 < s) (σ : Fin s ↪ Fin M) {ρ D : ℝ}
    (hsize : (M : ℝ) - (s : ℝ) ≤ ρ * (M : ℝ))
    (hdegree : ∀ i a, D ≤ conditionalDegree P (uniformWeight (Fin M)) i (σ a)) :
    (P.clone σ).CoordinateDegreeAtLeast (uniformWeight (Fin s)) (D - 3 * ρ) := by
  intro i a _
  exact (sub_le_sub_right (hdegree i a) _).trans
    (P.conditionalDegree_uniform_clone_lower hM hs σ hsize i a)

end SingletonTransfer.Palette
