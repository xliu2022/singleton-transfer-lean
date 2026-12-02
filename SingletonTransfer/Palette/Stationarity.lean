module

public import SingletonTransfer.Palette.Lagrangian
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Conditional degrees and stationarity of optimal weights

The conditional degrees are finite sums obtained by fixing one tuple position.
They give the actual derivatives of the palette polynomial. A two-color mass
transfer proves equality of the total conditional degrees on the positive
support of any maximizing probability weight; Euler's identity then computes
their common value.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators Topology

universe u
variable {k : ℕ} {V : Type u}

/-- The conditional degree at one prescribed position and color. -/
noncomputable def conditionalDegree (P : Palette k V) (w : V → ℝ)
    (s : Fin k) (x : V) : ℝ := by
  classical
  exact ∑ t ∈ P.tuples,
    if t s = x then ∏ i ∈ Finset.univ.erase s, w (t i) else 0

/-- The sum of the conditional degrees over all tuple positions. -/
noncomputable def totalDegree (P : Palette k V) (w : V → ℝ) (x : V) : ℝ :=
  ∑ s, conditionalDegree P w s x

theorem conditionalDegree_nonneg (P : Palette k V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (s : Fin k) (x : V) :
    0 ≤ conditionalDegree P w s x := by
  classical
  apply Finset.sum_nonneg
  intro t _
  split
  · exact Finset.prod_nonneg fun i _ => hw (t i)
  · exact le_rfl

theorem totalDegree_nonneg (P : Palette k V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (x : V) : 0 ≤ totalDegree P w x :=
  Finset.sum_nonneg fun s _ => conditionalDegree_nonneg P hw s x

variable [Fintype V]

/-- Pairing the degree vector with any direction gives the differentiated
tuple expansion, including repeated colors in allowed tuples. -/
theorem sum_mul_totalDegree (P : Palette k V) (w d : V → ℝ) :
    (∑ x, d x * totalDegree P w x) =
      ∑ t ∈ P.tuples, ∑ s, d (t s) * ∏ i ∈ Finset.univ.erase s, w (t i) := by
  classical
  simp_rw [totalDegree, conditionalDegree, Finset.mul_sum, mul_ite, mul_zero]
  calc
    _ = ∑ s : Fin k, ∑ t ∈ P.tuples, ∑ x : V,
        if t s = x then d x * ∏ i ∈ Finset.univ.erase s, w (t i) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑ s : Fin k, ∑ t ∈ P.tuples,
        d (t s) * ∏ i ∈ Finset.univ.erase s, w (t i) := by simp
    _ = _ := Finset.sum_comm

/-- Euler's identity for the homogeneous palette polynomial. -/
theorem sum_weight_mul_totalDegree (P : Palette k V) (w : V → ℝ) :
    (∑ x, w x * totalDegree P w x) = (k : ℝ) * weightedValue P w := by
  classical
  rw [sum_mul_totalDegree]
  calc
    _ = ∑ t ∈ P.tuples, ∑ _s : Fin k, ∏ i, w (t i) := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.mul_prod_erase Finset.univ (fun i : Fin k => w (t i)) (Finset.mem_univ s)
    _ = _ := by simp [weightedValue, Finset.mul_sum]

/-- The finite polynomial has the expected derivative in every direction. -/
theorem hasDerivAt_weightedValue_line (P : Palette k V) (w d : V → ℝ) :
    HasDerivAt (fun a : ℝ => weightedValue P (fun x => w x + a * d x))
      (∑ x, d x * totalDegree P w x) 0 := by
  classical
  have ht (t : Fin k → V) :
      HasDerivAt (fun a : ℝ => ∏ i, (w (t i) + a * d (t i)))
        (∑ s, d (t s) * ∏ i ∈ Finset.univ.erase s, w (t i)) 0 := by
    simpa [smul_eq_mul, mul_comm] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ =>
        ((hasDerivAt_id (0 : ℝ)).mul_const (d (t i))).const_add (w (t i))))
  have h := HasDerivAt.fun_sum (u := P.tuples) (fun t _ => ht t)
  rw [← sum_mul_totalDegree P w d] at h
  simpa only [weightedValue] using h

/-- Move one unit of mass toward `x` and away from `y`. -/
noncomputable def massTransferDirection (x y : V) (v : V) : ℝ := by
  classical
  exact (if v = x then 1 else 0) - (if v = y then 1 else 0)

/-- A mass transfer of size `a` between two colors. -/
noncomputable def transferWeight (w : V → ℝ) (x y : V) (a : ℝ) (v : V) : ℝ :=
  w v + a * massTransferDirection x y v

omit [Fintype V] in
@[simp] theorem transferWeight_zero (w : V → ℝ) (x y : V) :
    transferWeight w x y 0 = w := by
  funext v
  simp [transferWeight]

theorem isProbabilityWeight_transferWeight {w : V → ℝ} (hw : IsProbabilityWeight w)
    {x y : V} (hxy : x ≠ y) {a : ℝ} (ha : a ∈ Set.Icc (-w x) (w y)) :
    IsProbabilityWeight (transferWeight w x y a) := by
  classical
  constructor
  · intro v
    by_cases hvx : v = x
    · subst v
      simp [transferWeight, massTransferDirection, hxy]
      linarith [ha.1]
    · by_cases hvy : v = y
      · subst v
        simp [transferWeight, massTransferDirection, Ne.symm hxy]
        linarith [ha.2]
      · simpa [transferWeight, massTransferDirection, hvx, hvy] using hw.1 v
  · simp only [transferWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [massTransferDirection, Finset.sum_sub_distrib, hw.2]

/-- At a maximum, the total conditional degrees agree on positive colors. -/
theorem totalDegree_eq_of_positive (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hopt : weightedValue P w = lagrangian P)
    {x y : V} (hx : 0 < w x) (hy : 0 < w y) :
    totalDegree P w x = totalDegree P w y := by
  classical
  by_cases hxy : x = y
  · simp [hxy]
  let f : ℝ → ℝ := fun a => weightedValue P (transferWeight w x y a)
  have hlocal : IsLocalMax f 0 := by
    apply (show IsMaxOn f (Set.Ioo (-w x) (w y)) 0 from ?_).isLocalMax
      (Ioo_mem_nhds (neg_lt_zero.mpr hx) hy)
    intro a ha
    change weightedValue P (transferWeight w x y a) ≤
      weightedValue P (transferWeight w x y 0)
    rw [transferWeight_zero, hopt]
    exact weightedValue_le_lagrangian P
      (isProbabilityWeight_transferWeight hw hxy ⟨ha.1.le, ha.2.le⟩)
  have hd : HasDerivAt f (totalDegree P w x - totalDegree P w y) 0 := by
    change HasDerivAt (fun a : ℝ => weightedValue P
      (fun v => w v + a * massTransferDirection x y v))
      (totalDegree P w x - totalDegree P w y) 0
    have h := hasDerivAt_weightedValue_line P w (massTransferDirection x y)
    simpa [massTransferDirection, sub_mul,
      Finset.sum_sub_distrib] using h
  exact sub_eq_zero.mp (hlocal.hasDerivAt_eq_zero hd)

/-- Every positive color of an optimal probability weighting has total degree
equal to the arity times the Lagrangian. No rainbow hypothesis is needed. -/
theorem totalDegree_eq_mul_lagrangian (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hopt : weightedValue P w = lagrangian P)
    {x : V} (hx : 0 < w x) : totalDegree P w x = (k : ℝ) * lagrangian P := by
  have heq (y : V) : w y * totalDegree P w y = w y * totalDegree P w x := by
    by_cases hy : 0 < w y
    · rw [totalDegree_eq_of_positive P hw hopt hy hx]
    · have hy0 : w y = 0 := le_antisymm (le_of_not_gt hy) (hw.1 y)
      simp [hy0]
  have hsum : (∑ y, w y * totalDegree P w y) = totalDegree P w x := by
    simp_rw [heq]
    rw [← Finset.sum_mul, hw.2, one_mul]
  rw [sum_weight_mul_totalDegree, hopt] at hsum
  exact hsum.symm

/-- The stationarity identity used in the manuscript. -/
theorem average_conditionalDegree_eq_lagrangian (P : Palette k V) (hk : 0 < k)
    {w : V → ℝ} (hw : IsProbabilityWeight w)
    (hopt : weightedValue P w = lagrangian P) {x : V} (hx : 0 < w x) :
    (1 / (k : ℝ)) * (∑ s, conditionalDegree P w s x) = lagrangian P := by
  change (1 / (k : ℝ)) * totalDegree P w x = _
  rw [totalDegree_eq_mul_lagrangian P hw hopt hx]
  have hknz : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ hknz, one_mul]

end SingletonTransfer.Palette
