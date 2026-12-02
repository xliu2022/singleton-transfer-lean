module

public import SingletonTransfer.Palette.RainbowCloning
public import SingletonTransfer.Palette.RainbowDegreeSampling
public import SingletonTransfer.Palette.CoordinateDegreeCloning
public import SingletonTransfer.Palette.AverageCoordinateDegree

/-! Coordinate and average degrees survive rainbow cloning with loss `3/L`.
No injectivity or symmetry is assumed of the original palette. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

theorem conditionalDegree_rainbowPart_lower (P : Palette 3 V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {b : ℝ}
    (hmax : ∀ y, w y ≤ b) (s : Fin 3) (x : V) :
    conditionalDegree P w s x - 3*b ≤ conditionalDegree P.rainbowPart w s x := by
  classical
  have hpoint (y z : V) :
      (if Fin.insertNth s x ![y,z] ∈ P.tuples then w y*w z else 0) ≤
        (if Fin.insertNth s x ![y,z] ∈ P.rainbowPart.tuples then w y*w z else 0) +
        (if y=x then w y*w z else 0) + (if z=x then w y*w z else 0) +
        (if y=z then w y*w z else 0) := by
    have hinj : Function.Injective (Fin.insertNth s x ![y,z]) ↔
        y ≠ z ∧ y ≠ x ∧ z ≠ x := by
      rw [injective_insertNth_iff, injective_pair_iff]
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    have hn := mul_nonneg (hw.1 y) (hw.1 z)
    simp only [mem_rainbowPart, hinj]
    split_ifs <;> simp_all
    linarith
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun y _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun z _ => hpoint y z))
  have hfirst : (∑ y : V, ∑ z : V, if y=x then w y*w z else 0) = w x := by
    simp [Finset.sum_ite_irrel, ← Finset.mul_sum, hw.2]
  have hsecond : (∑ y : V, ∑ z : V, if z=x then w y*w z else 0) = w x := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, hw.2, one_mul]
  have hthird : (∑ y : V, ∑ z : V, if y=z then w y*w z else 0) ≤ b := by
    calc
      _ = ∑ y, w y*w y := by simp
      _ ≤ ∑ y, w y*b := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hmax y) (hw.1 y)
      _ = b := by rw [← Finset.sum_mul, hw.2, one_mul]
  simp only [Finset.sum_add_distrib] at hs
  rw [hfirst, hsecond] at hs
  rw [conditionalDegree_three_eq, conditionalDegree_three_eq]
  linarith only [hs, hthird, hmax x]

theorem conditionalDegree_rainbowBlowup_lower (P : Palette 3 V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {L : ℕ} (hL : 0 < L)
    (s : Fin 3) (x : V × Fin L) :
    conditionalDegree P w s x.1 - 3/(L : ℝ) ≤
      conditionalDegree (P.rainbowBlowup L) (splitWeight L w) s x := by
  have h := conditionalDegree_rainbowPart_lower (P.blowup L) (hw.splitWeight hL)
    (fun y => div_le_div_of_nonneg_right (hw.le_one y.1) (Nat.cast_nonneg L)) s x
  rw [blowup, conditionalDegree_clone, pushWeight_splitWeight w hL] at h
  simpa only [rainbowBlowup, blowup, mul_one_div] using h

theorem averageCoordinateDegree_rainbowBlowup_lower (P : Palette 3 V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {L : ℕ} (hL : 0 < L)
    (x : V × Fin L) :
    averageCoordinateDegree P w x.1 - 3/(L : ℝ) ≤
      averageCoordinateDegree (P.rainbowBlowup L) (splitWeight L w) x := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
    (fun s _ => conditionalDegree_rainbowBlowup_lower P hw hL s x)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  dsimp only [averageCoordinateDegree]
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs]

end SingletonTransfer.Palette
