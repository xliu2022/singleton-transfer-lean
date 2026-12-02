module

public import SingletonTransfer.Palette.RootLabelTemplate
public import SingletonTransfer.Palette.CoordinateRectangleLoss
public import SingletonTransfer.Palette.RootForcing

/-!
# Actual link and shadow bounds from repaired root labels

The numerical available-mass expressions control literal missing pairs.
All conclusions pass through a genuine homomorphism into the original
palette, so the data tests and shadow nonneighbors concern that palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v
variable {q : ℕ} {V : Type u} {U : Type v} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem rootLabel_data_degreeAtLeast (P : Palette 3 V) (ρ : V → Option (Fin q))
    (hρ : NoRepeatedRootLabels P ρ) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hD : 0 < mass μ (rootDataColors ρ)) {d a : ℝ}
    (hdeg : P.CoordinateDegreeAtLeast μ d)
    (hbound : dataLinkMixedAvailable (rootBlockMass μ ρ) +
      a * (1 - ∑ i, rootBlockMass μ ρ i) ^ 2 ≤ d) :
    (P.induce (rootDataColors ρ)).CoordinateDegreeAtLeast
      (normalizedRestriction μ (rootDataColors ρ)) a := by
  have hmass : mass μ (rootDataColors ρ) = 1 - ∑ i, rootBlockMass μ ρ i := by
    linarith only [rootDataMass_add_rootBlockMass hμ ρ]
  have hT : 0 < (1 - ∑ i, rootBlockMass μ ρ i) ^ 2 := by rw [← hmass]; positivity
  intro s x hx
  have hxμ : 0 < μ x.val := by
    have hne : μ x.val ≠ 0 := by
      intro hz
      simp only [normalizedRestriction, hz, zero_div, lt_self_iff_false] at hx
    exact lt_of_le_of_ne (hμ.1 _) (Ne.symm hne)
  have hupper := conditionalDegree_mono_tuples (subset_rootLabelTemplate P ρ hρ) hμ.1 s x.val
  rw [rootLabelTemplate_data_degree P ρ hμ hD] at hupper
  have hlow := hdeg s x.val hxμ
  apply (mul_le_mul_iff_of_pos_left hT).mp
  nlinarith only [hupper, hlow, hbound]

theorem rootLabel_missing_data_probability_le (P : Palette 3 V) (Q : Palette 3 U)
    (f : Hom P Q) (ρ : V → Option (Fin q)) (hρ : NoRepeatedRootLabels P ρ)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (hD : 0 < mass μ (rootDataColors ρ))
    {d ζ : ℝ} (hdeg : P.CoordinateDegreeAtLeast μ d)
    {x : V} {i : Fin q} (hx : ρ x = some i) (hxμ : 0 < μ x)
    (hbound : rootLinkAvailable (rootBlockMass μ ρ) i - d ≤
      ζ * (1 - ∑ j, rootBlockMass μ ρ j) ^ 2) (s : Fin 3) :
    mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ (rootDataColors ρ)))
      (fun a => if Fin.insertNth s (f x) ![f (a 0).val, f (a 1).val] ∉ Q.tuples
        then (1 : ℝ) else 0) ≤ ζ := by
  have hmass : mass μ (rootDataColors ρ) = 1 - ∑ j, rootBlockMass μ ρ j := by
    linarith only [rootDataMass_add_rootBlockMass hμ ρ]
  have hrect := square_missing_probability_mul_mass_le P (rootLabelTemplate P ρ)
    (subset_rootLabelTemplate P ρ hρ) hμ.1 (rootDataColors ρ) hD s x (by
      intro y hy z hz
      exact rootLabelTemplate_root_data_data P ρ s hx
        ((mem_rootDataColors ρ y).mp hy) ((mem_rootDataColors ρ z).mp hz))
  rw [rootLabelTemplate_root_degree P ρ hμ s hx] at hrect
  have hlow := hdeg s x hxμ
  have hbase : mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ (rootDataColors ρ)))
      (fun a => if Fin.insertNth s x ![(a 0).val, (a 1).val] ∉ P.tuples
        then (1 : ℝ) else 0) ≤ ζ := by
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hD)).mp
    rw [hmass] at hrect ⊢
    nlinarith only [hrect, hlow, hbound]
  apply le_trans _ hbase
  apply mean_mono (isProbabilityWeight_pi
    (fun _ : Fin 2 => isProbabilityWeight_normalizedRestriction hμ.1 _ hD)).1
  intro a
  by_cases ht : Fin.insertNth s x ![(a 0).val, (a 1).val] ∈ P.tuples
  · have hmap := f.map_tuple _ ht
    rw [comp_insertNth] at hmap
    have hp : f ∘ ![(a 0).val, (a 1).val] = ![f (a 0).val, f (a 1).val] := by
      funext j
      fin_cases j <;> rfl
    rw [hp] at hmap
    simp only [ht, hmap, not_true_eq_false, ite_false, le_refl]
  · simp only [ht, not_false_eq_true, ite_true]
    split <;> norm_num

omit [Fintype V] in
theorem cooccurs_insertNth_first {Q : Palette 3 U} {s : Fin 3} {x y z : U}
    (ht : Fin.insertNth s x ![y, z] ∈ Q.tuples) : Q.Cooccurs x y := by
  refine ⟨_, ht, s, s.succAbove 0, Ne.symm (s.succAbove_ne 0), ?_, ?_⟩
  · simp only [Fin.insertNth_apply_same]
  · simp only [Fin.insertNth_apply_succAbove, Matrix.cons_val_zero]

/-- A nonneighbor in another root block loses every pair completed by a
data color. The bound counts the actual original-target shadow. -/
theorem rootLabel_cross_nonneighbor_mass_le (P : Palette 3 V) (Q : Palette 3 U)
    (f : Hom P Q) (ρ : V → Option (Fin q)) (hρ : NoRepeatedRootLabels P ρ)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (hD : 0 < mass μ (rootDataColors ρ))
    {d e : ℝ} (hdeg : P.CoordinateDegreeAtLeast μ d)
    {x : V} {i j : Fin q} (hij : i ≠ j) (hx : ρ x = some i) (hxμ : 0 < μ x)
    (hbound : rootLinkAvailable (rootBlockMass μ ρ) i - d ≤
      e * rootBlockMass μ ρ j * (1 - ∑ r, rootBlockMass μ ρ r)) :
    mass μ ((rootBlockColors ρ j).filter fun y => ¬ Q.Cooccurs (f x) (f y)) ≤
      e * rootBlockMass μ ρ j := by
  let R := (rootBlockColors ρ j).filter fun y => ¬ Q.Cooccurs (f x) (f y)
  have hrect := missing_rectangle_mass_le P (rootLabelTemplate P ρ)
    (subset_rootLabelTemplate P ρ hρ) hμ.1 R (rootDataColors ρ) 0 x (by
      intro y hy z hz
      exact rootLabelTemplate_root_root_data P ρ 0 hij hx
        ((mem_rootBlockColors ρ j y).mp (Finset.mem_filter.mp hy).1)
        ((mem_rootDataColors ρ z).mp hz)) (by
      intro y hy z _ ht
      have hmap := f.map_tuple _ ht
      have he : f ∘ Fin.insertNth (0 : Fin 3) x ![y, z] = ![f x, f y, f z] := by
        funext l
        fin_cases l <;> rfl
      rw [he] at hmap
      exact (Finset.mem_filter.mp hy).2
        ⟨![f x, f y, f z], hmap, 0, 1, by decide, rfl, rfl⟩)
  rw [rootLabelTemplate_root_degree P ρ hμ 0 hx] at hrect
  have hmass : mass μ (rootDataColors ρ) = 1 - ∑ r, rootBlockMass μ ρ r := by
    linarith only [rootDataMass_add_rootBlockMass hμ ρ]
  have hlow := hdeg 0 x hxμ
  apply (mul_le_mul_iff_of_pos_right hD).mp
  rw [hmass] at hrect ⊢
  linarith only [hrect, hlow, hbound]

end SingletonTransfer.Palette
