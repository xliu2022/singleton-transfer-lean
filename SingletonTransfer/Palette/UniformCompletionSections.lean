module

public import SingletonTransfer.Palette.CompletionDegree
public import SingletonTransfer.Palette.UniformCoordinateSections

/-!
# Uniform completion lines

Fixing the two other coordinates leaves one literal completion line.
The line sizes, their disjoint unions, and the degree/cardinality formula
retain all input pairs, including pairs of equal colours.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel Reduced.Sampling

attribute [local instance] Classical.propDecidable
variable {M : ℕ}

def completionInputs (i : Fin 3) (x : Fin 3 → Fin M) : Fin 2 → Fin M :=
  Fin.removeNth i x

theorem completionInputs_eq_iff (i : Fin 3) (x y : Fin 3 → Fin M) :
    completionInputs i x = completionInputs i y ↔ ∀ j, j ≠ i → x j = y j := by
  constructor
  · intro h j hj
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h l
  · intro h
    funext l
    exact h (i.succAbove l) (Fin.succAbove_ne i l)

@[simp] theorem completionInputs_insertNth (i : Fin 3) (v : Fin M) (a : Fin 2 → Fin M) :
    completionInputs i (Fin.insertNth i v a) = a :=
  Fin.removeNth_insertNth (α := fun _ : Fin 3 => Fin M) i v a

def uniformCompletionDegree (P : Palette 3 (Fin M)) (i : Fin 3)
    (a : Fin 2 → Fin M) : ℝ :=
  ((P.tuples.filter fun x => completionInputs i x = a).card : ℝ) / M

theorem completion_section_eq_image (P : Palette 3 (Fin M)) (i : Fin 3)
    (a : Fin 2 → Fin M) :
    (P.tuples.filter fun x => completionInputs i x = a) =
      (Finset.univ.filter fun v => Fin.insertNth i v a ∈ P.tuples).image
        (fun v => Fin.insertNth i v a) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, ha⟩
    have he : Fin.insertNth i (x i) a = x := by
      rw [← ha]
      simp only [completionInputs, Fin.insertNth_removeNth, Function.update_eq_self]
    exact ⟨x i, he.symm ▸ hx, he⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, Fin.removeNth_insertNth (α := fun _ : Fin 3 => Fin M) i v a⟩

theorem uniformCompletionDegree_eq_mean (P : Palette 3 (Fin M)) (i : Fin 3)
    (a : Fin 2 → Fin M) : uniformCompletionDegree P i a =
      mean (uniformFinWeight M) (fun v => indicator P.tuples (Fin.insertNth i v a)) := by
  rw [uniformCompletionDegree, completion_section_eq_image, Finset.card_image_of_injective _
    (Fin.insertNth_left_injective (α := fun _ : Fin 3 => Fin M) (p := i) a)]
  simp only [mean, uniformFinWeight, indicator, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_div, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp only [zero_div]

theorem uniformCompletionDegree_eq_updated_mean (P : Palette 3 (Fin M)) (i : Fin 3)
    (x : Fin 3 → Fin M) : uniformCompletionDegree P i (completionInputs i x) =
      mean (uniformFinWeight M) (fun v => indicator P.tuples (Function.update x i v)) := by
  rw [uniformCompletionDegree_eq_mean]
  simp only [completionInputs, Fin.insertNth_removeNth]

theorem card_full_completion_section (i : Fin 3) (a : Fin 2 → Fin M) :
    ((Finset.univ : Finset (Fin 3 → Fin M)).filter fun x => completionInputs i x = a).card = M := by
  have he : (Finset.univ : Finset (Fin M)).image (fun v => Fin.insertNth i v a) =
      (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun x => completionInputs i x = a) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨v, rfl⟩
      exact Fin.removeNth_insertNth (α := fun _ : Fin 3 => Fin M) i v a
    · intro hx
      refine ⟨x i, ?_⟩
      rw [← hx]
      simp only [completionInputs, Fin.insertNth_removeNth, Function.update_eq_self]
  rw [← he, Finset.card_image_of_injective _
    (Fin.insertNth_left_injective (α := fun _ : Fin 3 => Fin M) (p := i) a),
    Finset.card_univ, Fintype.card_fin]

theorem card_full_completion_union (i : Fin 3) (B : Finset (Fin 2 → Fin M)) :
    ((Finset.univ : Finset (Fin 3 → Fin M)).filter fun x => completionInputs i x ∈ B).card =
      M * B.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin 3 → Fin M)) B (completionInputs i)
  simp only [card_full_completion_section, Finset.sum_const, smul_eq_mul] at h
  exact h.symm.trans (Nat.mul_comm _ _)

theorem card_completion_union_le (P : Palette 3 (Fin M))
    (i : Fin 3) (B : Finset (Fin 2 → Fin M)) {D : ℝ}
    (hB : ∀ a ∈ B, uniformCompletionDegree P i a ≤ D) (hM : 0 < M) :
    ((P.tuples.filter fun x => completionInputs i x ∈ B).card : ℝ) ≤ D * M * (B.card : ℝ) := by
  have hpoint (a : Fin 2 → Fin M) (ha : a ∈ B) :
      ((P.tuples.filter fun x => completionInputs i x = a).card : ℝ) ≤ D * M :=
    (div_le_iff₀ (Nat.cast_pos.mpr hM)).mp (hB a ha)
  have hsum := Finset.sum_le_sum (s := B) hpoint
  have he : (∑ a ∈ B, ((P.tuples.filter fun x => completionInputs i x = a).card : ℝ)) =
      ((P.tuples.filter fun x => completionInputs i x ∈ B).card : ℝ) := by
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter P.tuples B (completionInputs i)
  simpa only [he, Finset.sum_const, nsmul_eq_mul, mul_comm (B.card : ℝ)] using hsum

end SingletonTransfer.Palette
