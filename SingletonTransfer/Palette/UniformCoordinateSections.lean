module

public import SingletonTransfer.Palette.CoordinateDegreePushforward
public import SingletonTransfer.Weighted.CoordinateCardinality

/-!
# Uniform ternary sections and unions of sections

Coordinate degrees of a finite ternary palette are the actual section
cardinalities divided by the square of the alphabet size. Summing over any
set of prescribed colors counts its union of sections exactly once.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open Reduced.Sampling

attribute [local instance] Classical.propDecidable

variable {M : ℕ}

theorem conditionalDegree_uniform_three (P : Palette 3 (Fin M))
    (i : Fin 3) (a : Fin M) :
    conditionalDegree P (uniformWeight (Fin M)) i a =
      ((P.tuples.filter fun x => x i = a).card : ℝ) / (M : ℝ) ^ 2 := by
  simp only [conditionalDegree, uniformWeight, Fintype.card_fin,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  norm_num only [Fintype.card_fin]
  ring

theorem sum_card_coordinate_sections (P : Palette 3 (Fin M))
    (i : Fin 3) (B : Finset (Fin M)) :
    (∑ a ∈ B, (P.tuples.filter fun x => x i = a).card) =
      (P.tuples.filter fun x => x i ∈ B).card :=
  Finset.sum_card_fiberwise_eq_card_filter P.tuples B (fun x => x i)

theorem card_full_coordinate_section (i : Fin 3) (a : Fin M) :
    ((Finset.univ : Finset (Fin 3 → Fin M)).filter fun x => x i = a).card = M ^ 2 := by
  have he : (Finset.univ : Finset (Fin 2 → Fin M)).image (Fin.insertNth i a) =
      (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun x => x i = a) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨y, rfl⟩
      exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => Fin M) i a y
    · intro hx
      refine ⟨Fin.removeNth i x, ?_⟩
      rw [Fin.insertNth_removeNth, ← hx, Function.update_eq_self]
  rw [← he, Finset.card_image_of_injective _
      (Fin.insertNth_right_injective (α := fun _ : Fin 3 => Fin M) (p := i) a),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem card_full_coordinate_union (i : Fin 3) (B : Finset (Fin M)) :
    ((Finset.univ : Finset (Fin 3 → Fin M)).filter fun x => x i ∈ B).card =
      M ^ 2 * B.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin 3 → Fin M)) B (fun x => x i)
  simp only [card_full_coordinate_section, Finset.sum_const, smul_eq_mul] at h
  exact h.symm.trans (Nat.mul_comm _ _)

/-- Bounding every section of a chosen set bounds its entire row union. -/
theorem card_coordinate_union_le (P : Palette 3 (Fin M))
    (i : Fin 3) (B : Finset (Fin M)) {D : ℝ}
    (hB : ∀ a ∈ B, conditionalDegree P (uniformWeight (Fin M)) i a ≤ D)
    (hM : 0 < M) :
    ((P.tuples.filter fun x => x i ∈ B).card : ℝ) ≤
      D * (M : ℝ) ^ 2 * (B.card : ℝ) := by
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hM) _
  have hpoint (a : Fin M) (ha : a ∈ B) :
      ((P.tuples.filter fun x => x i = a).card : ℝ) ≤ D * (M : ℝ) ^ 2 := by
    have h := hB a ha
    rw [conditionalDegree_uniform_three, div_le_iff₀ hM2] at h
    exact h
  have hsum := Finset.sum_le_sum (s := B) hpoint
  have he : (∑ a ∈ B, ((P.tuples.filter fun x => x i = a).card : ℝ)) =
      ((P.tuples.filter fun x => x i ∈ B).card : ℝ) := by
    exact_mod_cast P.sum_card_coordinate_sections i B
  simpa only [he, Finset.sum_const, nsmul_eq_mul, mul_comm (B.card : ℝ)] using hsum

end SingletonTransfer.Palette
