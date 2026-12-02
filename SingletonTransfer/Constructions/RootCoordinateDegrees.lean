module

public import SingletonTransfer.Constructions.RootDegreeSections

/-!
# Exact ternary coordinate degrees of the root extension

The formulas separate the actual data section from the mixed tuples and
retain the sum of squares of the individual root masses. Root masses need
not be equal, data colors may repeat, and zero-weight colors are included.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

private theorem sum_off_diagonal {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ) :
    (∑ x : X, ∑ y : X, if x ≠ y then w x * w y else 0) =
      (∑ x, w x) ^ 2 - ∑ x, w x ^ 2 := by
  classical
  have hpoint (x y : X) : (if x ≠ y then w x * w y else 0) +
      (if x = y then w x * w y else 0) = w x * w y := by
    by_cases h : x = y <;> simp [h]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl
    (fun x _ => Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl (fun y _ => hpoint x y))
  simp only [Finset.sum_add_distrib] at hsum
  have hdiag : (∑ x : X, ∑ y : X, if x = y then w x * w y else 0) =
      ∑ x, w x ^ 2 := by simp [pow_two]
  have htotal : (∑ x : X, ∑ y : X, w x * w y) = (∑ x, w x) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [hdiag, htotal] at hsum
  linarith

private theorem sum_zero_one_atom {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ) (r : X) :
    (∑ x, if x = r then 0 else w x) = (∑ x, w x) - w r := by
  classical
  have hpoint (x : X) : (if x = r then 0 else w x) +
      (if x = r then w x else 0) = w x := by
    by_cases h : x = r <;> simp [h]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib] at hsum
  simpa using eq_sub_of_add_eq hsum

variable {q : ℕ} {V : Type u} [Fintype V]

/-- The data coordinate keeps its exact internal section, while all
mixed sections contribute through the total root mass and its squares. -/
theorem conditionalDegree_rootExtension_data_raw (P : Palette 3 V)
    (w : V ⊕ Fin q → ℝ) (s : Fin 3) (x : V) :
    conditionalDegree (P.rootExtension q) w s (Sum.inl x) =
      conditionalDegree P (w ∘ Sum.inl) s x +
      2 * (∑ y : V, w (Sum.inl y)) * (∑ r : Fin q, w (Sum.inr r)) +
      (∑ r : Fin q, w (Sum.inr r)) ^ 2 - ∑ r : Fin q, w (Sum.inr r) ^ 2 := by
  classical
  rw [conditionalDegree_three_eq]
  simp_rw [Fintype.sum_sum_type]
  simp only [mem_rootExtension_insertNth_data_data, mem_rootExtension_insertNth_data_root,
    mem_rootExtension_insertNth_root_data, mem_rootExtension_insertNth_data_roots,
    ↓reduceIte, Finset.sum_add_distrib]
  have hdata := conditionalDegree_three_eq P (w ∘ Sum.inl) s x
  simp only [Function.comp_apply] at hdata
  rw [← hdata, sum_off_diagonal]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The weighted section at one prescribed root excludes that root
from both other positions and excludes their mutual root collision. -/
theorem conditionalDegree_rootExtension_root_raw (P : Palette 3 V)
    (w : V ⊕ Fin q → ℝ) (s : Fin 3) (r : Fin q) :
    conditionalDegree (P.rootExtension q) w s (Sum.inr r) =
      ((∑ x : V, w (Sum.inl x)) + (∑ b : Fin q, w (Sum.inr b)) - w (Sum.inr r)) ^ 2 -
        (∑ b : Fin q, w (Sum.inr b) ^ 2) + w (Sum.inr r) ^ 2 := by
  classical
  let instSumColourDecEq : DecidableEq (V ⊕ Fin q) := Classical.decEq _
  let v : Fin q → ℝ := fun b => if b = r then 0 else w (Sum.inr b)
  have hv : (∑ b, v b) = (∑ b, w (Sum.inr b)) - w (Sum.inr r) :=
    sum_zero_one_atom (fun b => w (Sum.inr b)) r
  have hv2 : (∑ b, v b ^ 2) = (∑ b, w (Sum.inr b) ^ 2) - w (Sum.inr r) ^ 2 := by
    simpa only [v, apply_ite (fun x : ℝ => x ^ 2), zero_pow (by decide : 2 ≠ 0)] using
      sum_zero_one_atom (fun b => w (Sum.inr b) ^ 2) r
  have hdd (x y : V) :
      (if Fin.insertNth s (Sum.inr r) ![Sum.inl x, Sum.inl y] ∈
        (P.rootExtension q).tuples then w (Sum.inl x) * w (Sum.inl y) else 0) =
        w (Sum.inl x) * w (Sum.inl y) := by
    simp only [mem_rootExtension_insertNth_root_iff, distinctRoots_pair_iff]
    simp [Fin.forall_fin_two]
  have hdr (x : V) (b : Fin q) :
      (if Fin.insertNth s (Sum.inr r) ![Sum.inl x, Sum.inr b] ∈
        (P.rootExtension q).tuples then w (Sum.inl x) * w (Sum.inr b) else 0) =
        w (Sum.inl x) * v b := by
    simp only [mem_rootExtension_insertNth_root_iff, distinctRoots_pair_iff]
    by_cases hbr : b = r <;> simp [Fin.forall_fin_two, v, hbr]
  have hrd (b : Fin q) (x : V) :
      (if Fin.insertNth s (Sum.inr r) ![Sum.inr b, Sum.inl x] ∈
        (P.rootExtension q).tuples then w (Sum.inr b) * w (Sum.inl x) else 0) =
        v b * w (Sum.inl x) := by
    simp only [mem_rootExtension_insertNth_root_iff, distinctRoots_pair_iff]
    by_cases hbr : b = r <;> simp [Fin.forall_fin_two, v, hbr]
  have hrr (b c : Fin q) :
      (if Fin.insertNth s (Sum.inr r) ![Sum.inr b, Sum.inr c] ∈
        (P.rootExtension q).tuples then w (Sum.inr b) * w (Sum.inr c) else 0) =
        if b ≠ c then v b * v c else 0 := by
    simp only [mem_rootExtension_insertNth_root_iff, distinctRoots_pair_iff]
    by_cases hbr : b = r <;> by_cases hcr : c = r <;> by_cases hbc : b = c <;>
      simp [Fin.forall_fin_two, v, hbr, hcr, hbc, ne_comm]
    intro h
    exact (hcr ((h (Ne.symm hbr)).symm)).elim
  rw [conditionalDegree_three_eq]
  simp_rw [Fintype.sum_sum_type]
  simp only [hdd, hdr, hrd, hrr, Finset.sum_add_distrib]
  rw [sum_off_diagonal]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hv, hv2]
  ring

/-- For a probability weighting, every data degree has the stated exact
internal contribution and universal mixed contribution. -/
theorem conditionalDegree_rootExtension_data (P : Palette 3 V)
    {w : V ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) (s : Fin 3) (x : V) :
    conditionalDegree (P.rootExtension q) w s (Sum.inl x) =
      1 - (∑ y : V, w (Sum.inl y)) ^ 2 - (∑ r : Fin q, w (Sum.inr r) ^ 2) +
        conditionalDegree P (w ∘ Sum.inl) s x := by
  have htotal : (∑ y : V, w (Sum.inl y)) + (∑ r : Fin q, w (Sum.inr r)) = 1 := by
    simpa only [Fintype.sum_sum_type] using hw.2
  rw [conditionalDegree_rootExtension_data_raw]
  nlinarith only [htotal]

/-- Every coordinate degree at a root depends only on that root mass and
the sum of squared root masses, with no symmetry assumption on the data. -/
theorem conditionalDegree_rootExtension_root (P : Palette 3 V)
    {w : V ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) (s : Fin 3) (r : Fin q) :
    conditionalDegree (P.rootExtension q) w s (Sum.inr r) =
      1 - 2 * w (Sum.inr r) + 2 * w (Sum.inr r) ^ 2 -
        ∑ b : Fin q, w (Sum.inr b) ^ 2 := by
  have htotal : (∑ x : V, w (Sum.inl x)) + (∑ b : Fin q, w (Sum.inr b)) = 1 := by
    simpa only [Fintype.sum_sum_type] using hw.2
  rw [conditionalDegree_rootExtension_root_raw, htotal]
  ring

end SingletonTransfer.Palette
