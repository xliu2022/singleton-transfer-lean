module

public import SingletonTransfer.Palette.CoordinateDegreeSections
public import SingletonTransfer.Palette.RationalWeights

/-!
# Exact coordinate degrees in full clones

Fixing one clone color is exactly the same as fixing its original color
after aggregating all remaining independent color weights. In particular,
integer multiplicities realize a rational weighting by one uniformly
weighted palette, with no loss in any coordinate degree.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

attribute [local instance] Classical.propDecidable

theorem conditionalDegree_clone (P : Palette (k + 1) V) (f : W → V)
    (w : W → ℝ) (s : Fin (k + 1)) (x : W) :
    conditionalDegree (P.clone f) w s x =
      conditionalDegree P (pushWeight f w) s (f x) := by
  classical
  have hcomp (t : Fin k → W) :
      f ∘ Fin.insertNth s x t = Fin.insertNth s (f x) (f ∘ t) := by
    funext i
    refine Fin.succAboveCases s ?_ (fun j => ?_) i
    · simp
    · simp
  rw [conditionalDegree_eq_section, conditionalDegree_eq_section]
  have h := sum_prod_pushWeight_mul f w
    (fun t : Fin k → V => if Fin.insertNth s (f x) t ∈ P.tuples then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, mem_clone, hcomp] using h.symm

omit [Fintype V] in
theorem pushWeight_pos_of_pos (f : W → V) {w : W → ℝ}
    (hw : ∀ x, 0 ≤ w x) {x : W} (hx : 0 < w x) : 0 < pushWeight f w (f x) := by
  classical
  exact hx.trans_le (Finset.single_le_sum
    (fun y (_ : y ∈ Finset.univ.filter (fun y => f y = f x)) => hw y)
    (by simp))

theorem CoordinateDegreeAtLeast.clone {P : Palette (k + 1) V} (f : W → V)
    {w : W → ℝ} (hw : ∀ x, 0 ≤ w x) {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast (Palette.pushWeight f w) d) :
    (P.clone f).CoordinateDegreeAtLeast w d := by
  intro s x hx
  rw [conditionalDegree_clone]
  exact hd s (f x) (pushWeight_pos_of_pos f hw hx)

section Counts

variable (n : V → ℕ)

/-- The uniformly weighted individual copies for prescribed multiplicities. -/
def uniformCountsWeight : (Σ x, Fin (n x)) → ℝ := fun _ => 1 / (∑ x, n x : ℕ)

theorem pushWeight_uniformCountsWeight :
    pushWeight Sigma.fst (uniformCountsWeight n) =
      fun x => (n x : ℝ) / (∑ y, n y : ℕ) := by
  classical
  funext x
  simp only [pushWeight, Finset.sum_filter, Fintype.sum_sigma, uniformCountsWeight]
  simp [Finset.sum_ite_irrel, div_eq_mul_inv]

theorem isProbabilityWeight_uniformCountsWeight (hn : 0 < ∑ x, n x) :
    IsProbabilityWeight (uniformCountsWeight n) := by
  constructor
  · intro x
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · have hnR : (∑ x, n x : ℕ) ≠ 0 := hn.ne'
    simp only [uniformCountsWeight, Finset.sum_const, Finset.card_univ,
      Fintype.card_sigma, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact div_self (Nat.cast_ne_zero.mpr hnR)

theorem conditionalDegree_clone_uniformCounts (P : Palette (k + 1) V)
    (s : Fin (k + 1)) (x : Σ v, Fin (n v)) :
    conditionalDegree (P.clone Sigma.fst) (uniformCountsWeight n) s x =
      conditionalDegree P (fun v => (n v : ℝ) / (∑ y, n y : ℕ)) s x.1 := by
  rw [conditionalDegree_clone, pushWeight_uniformCountsWeight]

theorem CoordinateDegreeAtLeast.uniformCountsClone (P : Palette (k + 1) V)
    {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast (fun v => (n v : ℝ) / (∑ y, n y : ℕ)) d) :
    (P.clone Sigma.fst).CoordinateDegreeAtLeast (uniformCountsWeight n) d := by
  apply CoordinateDegreeAtLeast.clone
  · intro x
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · simpa only [pushWeight_uniformCountsWeight] using hd

end Counts
end SingletonTransfer.Palette
