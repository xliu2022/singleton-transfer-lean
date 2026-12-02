module

public import SingletonTransfer.Palette.ForbiddenGap
public import SingletonTransfer.Palette.CoordinateClassCapacity
public import SingletonTransfer.Constructions.EffectiveRootPinning
public import SingletonTransfer.Palette.EffectiveRootRepairCore

/-!
# Numerical parameters computed from the finite vertex-pair input

A sum of the input tuple counts supplies a positive rational forbidden
gap without selecting an input member at runtime. The pinning and repair
parameters are then executable functions of this gap and the root count.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v
variable {ι : Type u} {W : ι → Type v} [Fintype ι]

def forbiddenTupleCount (A : ∀ i, Palette 3 (W i)) : ℕ :=
  1 + ∑ i, (A i).tuples.card

def effectiveForbiddenGap (A : ∀ i, Palette 3 (W i)) : ℚ :=
  1 / (forbiddenTupleCount A : ℚ)

theorem forbiddenTupleCount_pos (A : ∀ i, Palette 3 (W i)) :
    0 < forbiddenTupleCount A := by unfold forbiddenTupleCount; omega

theorem tupleCard_le_forbiddenTupleCount (A : ∀ i, Palette 3 (W i)) (i : ι) :
    (A i).tuples.card ≤ forbiddenTupleCount A :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le (A j).tuples.card) (Finset.mem_univ i)).trans
    (by unfold forbiddenTupleCount; omega)

theorem effectiveForbiddenGap_pos (A : ∀ i, Palette 3 (W i)) :
    0 < effectiveForbiddenGap A := div_pos zero_lt_one (Nat.cast_pos.mpr (forbiddenTupleCount_pos A))

theorem effectiveForbiddenGap_le_one (A : ∀ i, Palette 3 (W i)) :
    effectiveForbiddenGap A ≤ 1 := by
  unfold effectiveForbiddenGap
  apply (div_le_one (Nat.cast_pos.mpr (forbiddenTupleCount_pos A) : (0 : ℚ) < _)).mpr
  exact_mod_cast forbiddenTupleCount_pos A

theorem effectiveForbiddenGap_le_inv (A : ∀ i, Palette 3 (W i)) (i : ι)
    (hi : (A i).tuples.Nonempty) :
    (effectiveForbiddenGap A : ℝ) ≤ 1 / ((A i).tuples.card : ℝ) := by
  simp only [effectiveForbiddenGap, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hi.card_pos)
    (Nat.cast_le.mpr (tupleCard_le_forbiddenTupleCount A i))

theorem deficientCoordinateCapacity_le_one_sub_effectiveGap
    [Nonempty ι] [∀ i, Fintype (W i)]
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (hR : ∀ i, (A i).Rainbow) :
    deficientCoordinateCapacity A ≤ 1-(effectiveForbiddenGap A : ℝ) := by
  classical
  let i : ι := Classical.choice inferInstance
  exact ((deficientCoordinateCapacity_le_deficientCapacity A hA (by decide)).trans
    (deficientCapacity_le_one_sub_inv_card A hA i (hR i))).trans
      (sub_le_sub_left (effectiveForbiddenGap_le_inv A i (hA i)) 1)

def effectiveRootCrossTolerance (q : ℕ) : ℚ := 1 / (4*((q : ℚ)+1))

theorem effectiveRootCrossTolerance_pos (q : ℕ) :
    0 < effectiveRootCrossTolerance q := by unfold effectiveRootCrossTolerance; positivity

theorem effectiveRootCrossTolerance_budget (q : ℕ) :
    ((q : ℝ)+1)*(effectiveRootCrossTolerance q : ℝ) < 1 := by
  have he : ((q : ℝ)+1)*(effectiveRootCrossTolerance q : ℝ) = 1/4 := by
    simp only [effectiveRootCrossTolerance, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    have hq : (q : ℝ)+1 ≠ 0 := ne_of_gt (by positivity)
    field_simp
  rw [he]
  norm_num

def effectiveVertexPairPinningSize (A : ∀ i, Palette 3 (W i)) (q : ℕ) : ℕ :=
  effectiveRootPinningSize q (effectiveForbiddenGap A)

def effectiveVertexPairPinningTolerance (A : ∀ i, Palette 3 (W i)) (q : ℕ) : ℚ :=
  effectiveRootPinningTolerance q (effectiveForbiddenGap A)

def effectiveVertexPairRepairTolerance (A : ∀ i, Palette 3 (W i)) (q : ℕ) (hq : 5 ≤ q) : ℚ :=
  effectiveRootRepairCoreTolerance q hq (effectiveForbiddenGap_pos A)
    (effectiveRootPinningTolerance_pos q (effectiveForbiddenGap A))
    (effectiveRootCrossTolerance_pos q)

theorem effectiveVertexPairRepairTolerance_pos
    (A : ∀ i, Palette 3 (W i)) (q : ℕ) (hq : 5 ≤ q) :
    0 < effectiveVertexPairRepairTolerance A q hq :=
  effectiveRootRepairCoreTolerance_pos q hq _ _ _

end SingletonTransfer.Palette
