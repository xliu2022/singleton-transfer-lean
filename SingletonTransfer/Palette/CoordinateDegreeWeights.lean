module

public import SingletonTransfer.Palette.CoordinateDegreeSections

/-!
# Scaling, positive support, and attained least coordinate degrees

The degree objective is homogeneous in the remaining coordinates. Every
probability weighting has a positive support color and, at positive arity,
an actual least coordinate degree on that support. This least value is
bounded by the compact degree capacity proved earlier.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u

variable {k : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

/-- Scaling all color weights scales a section by the appropriate power. -/
theorem conditionalDegree_smul (P : Palette (k + 1) V) (c : ℝ)
    (w : V → ℝ) (s : Fin (k + 1)) (x : V) :
    conditionalDegree P (fun v => c * w v) s x = c ^ k * conditionalDegree P w s x := by
  classical
  rw [conditionalDegree_eq_section, conditionalDegree_eq_section]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : Fin.insertNth s x t ∈ P.tuples <;> simp only [ht, ↓reduceIte, mul_zero]

theorem IsProbabilityWeight.exists_pos {w : V → ℝ} (hw : IsProbabilityWeight w) :
    ∃ x, 0 < w x := by
  have hsum : 0 < ∑ x, w x := by rw [hw.2]; norm_num
  obtain ⟨x, _, hx⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hw.1 x)).mp hsum
  exact ⟨x, hx⟩

/-- Any supported lower degree bound lies below capacity; separate
nonnegativity and unit-interval hypotheses on that bound are unnecessary. -/
theorem CoordinateDegreeAtLeast.le_capacity_of_probabilityWeight
    (P : Palette k V) (hk : 0 < k) {w : V → ℝ} (hw : IsProbabilityWeight w)
    {d : ℝ} (hd : P.CoordinateDegreeAtLeast w d) : d ≤ coordinateDegreeCapacity P := by
  by_cases hd0 : d ≤ 0
  · exact hd0.trans (coordinateDegreeCapacity_nonneg P)
  · have hd1 : d ≤ 1 :=
      (CoordinateDegreeAtLeast.le_weightedValue P hk hw hd).trans (weightedValue_le_one P hw)
    exact CoordinateDegreeAtLeast.le_capacity P hw ⟨(lt_of_not_ge hd0).le, hd1⟩ hd

/-- At every fixed probability weighting there is an actual positive
color and position whose coordinate degree is at most the capacity. -/
theorem exists_conditionalDegree_le_capacity (P : Palette k V) (hk : 0 < k)
    {w : V → ℝ} (hw : IsProbabilityWeight w) :
    ∃ (s : Fin k) (x : V), 0 < w x ∧ conditionalDegree P w s x ≤ coordinateDegreeCapacity P := by
  classical
  let S : Finset (Fin k × V) := Finset.univ.filter (fun p => 0 < w p.2)
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hw.exists_pos
    exact ⟨(⟨0, hk⟩, x), by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hx]⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => conditionalDegree P w p.1 p.2) hS
  have hbound : P.CoordinateDegreeAtLeast w (conditionalDegree P w p.1 p.2) := by
    intro s x hx
    exact hmin (s, x) (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hx])
  exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2,
    CoordinateDegreeAtLeast.le_capacity_of_probabilityWeight P hk hw hbound⟩

/-- At an optimal weighting its supported least coordinate degree is
exactly the maximum capacity, and all other supported degrees are larger. -/
theorem exists_minimum_conditionalDegree_eq_capacity [Nonempty V]
    (P : Palette k V) (hk : 0 < k) :
    ∃ w, IsProbabilityWeight w ∧ P.CoordinateDegreeAtLeast w (coordinateDegreeCapacity P) ∧
      ∃ (s : Fin k) (x : V), 0 < w x ∧ conditionalDegree P w s x = coordinateDegreeCapacity P := by
  obtain ⟨w, hw, hdeg⟩ := exists_coordinateDegreeAtLeast_capacity P
  obtain ⟨s, x, hx, hle⟩ := exists_conditionalDegree_le_capacity P hk hw
  exact ⟨w, hw, hdeg, s, x, hx, hle.antisymm (hdeg s x hx)⟩

@[simp] theorem coordinateDegreeCapacity_empty (hk : 0 < k) :
    coordinateDegreeCapacity (empty k V) = 0 := by
  apply le_antisymm _ (coordinateDegreeCapacity_nonneg _)
  simpa only [lagrangian_empty] using coordinateDegreeCapacity_le_lagrangian (empty k V) hk

@[simp] theorem coordinateDegreeCapacity_of_isEmpty [IsEmpty V]
    (P : Palette k V) (hk : 0 < k) : coordinateDegreeCapacity P = 0 := by
  apply le_antisymm _ (coordinateDegreeCapacity_nonneg _)
  simpa only [lagrangian_of_isEmpty] using coordinateDegreeCapacity_le_lagrangian P hk

end SingletonTransfer.Palette
