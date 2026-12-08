module

public import SingletonTransfer.Structure.NearCompleteTripleAlgebra

/-!
# Centered polynomial estimates for a sparse regular deletion

The estimates use real coordinates of the actual edge polynomials.
Regularity cancels the linear term; bounded coordinate deviations control
the remaining quadratic and cubic terms by their squared Euclidean norm.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.NearComplete

open KGraph Palette
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem weightedValue_constant (S : KGraph 3 V) (a : ℝ) :
    weightedValue S.toPalette (fun _ => a) = 6 * (S.edges.card : ℝ) * a ^ 3 := by
  rw [weightedValue_toPalette]
  have he : (∑ e ∈ S.edges, ∏ _v ∈ e, a) = (S.edges.card : ℝ) * a ^ 3 := by
    calc
      _ = ∑ _e ∈ S.edges, a ^ 3 := Finset.sum_congr rfl
        (fun e he => by simp only [Finset.prod_const, S.uniform e he])
      _ = _ := by simp
  rw [he]
  norm_num
  ring

/-- A bounded first coordinate controls a triple product by the sum of
the three squared coordinates. The deliberately coarse bound is uniform. -/
theorem abs_mul_three_le {x y z η : ℝ} (hη : 0 ≤ η) (hx : |x| ≤ η) :
    |x * y * z| ≤ η * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hyz : |y * z| ≤ (y ^ 2 + z ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|y| - |z|), sq_abs y, sq_abs z]
  calc
    _ = |x| * |y * z| := by rw [mul_assoc, abs_mul]
    _ ≤ η * ((y ^ 2 + z ^ 2) / 2) := mul_le_mul hx hyz (abs_nonneg _) hη
    _ ≤ η * (x ^ 2 + y ^ 2 + z ^ 2) := mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg x, sq_nonneg y, sq_nonneg z]) hη

theorem centered_triple_product_lower {a x y z η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hx : |x| ≤ η) :
    a ^ 3 + a ^ 2 * (x + y + z) - (a + η) * (x ^ 2 + y ^ 2 + z ^ 2) ≤
      (a + x) * (a + y) * (a + z) := by
  have hp : -(x ^ 2 + y ^ 2 + z ^ 2) ≤ x * y + x * z + y * z := by
    nlinarith only [sq_nonneg (x + y + z), sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hq := mul_le_mul_of_nonneg_left hp ha
  have hc := (abs_le.mp (abs_mul_three_le (y := y) (z := z) hη hx)).1
  nlinarith only [hq, hc]

/-- Summing the genuine edge expansions cancels the linear term for a
3-regular deleted graph. -/
theorem regular_centered_lower (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (a η : ℝ) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (y : V → ℝ) (hy : ∑ v, y v = 0) (hbound : ∀ v, |y v| ≤ η) :
    weightedValue S.toPalette (fun _ => a) -
        18 * (a + η) * (∑ v, y v ^ 2) ≤
      weightedValue S.toPalette (fun v => a + y v) := by
  have he (e : Finset V) (he : e ∈ S.edges) :
      a ^ 3 + a ^ 2 * (∑ v ∈ e, y v) - (a + η) * (∑ v ∈ e, y v ^ 2) ≤
        ∏ v ∈ e, (a + y v) := by
    obtain ⟨x, z, t, hxz, hxt, hzt, rfl⟩ := Finset.card_eq_three.mp (S.uniform e he)
    simpa [Finset.sum_insert, Finset.prod_insert, hxz, hxt, hzt, add_assoc, mul_assoc] using
      centered_triple_product_lower (x := y x) (y := y z) (z := y t) ha hη (hbound x)
  have hs := Finset.sum_le_sum he
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
  rw [sum_edges_sum_vertices_regular S hdeg, hy, mul_zero, mul_zero, add_zero,
    sum_edges_sum_vertices_regular S hdeg] at hs
  rw [weightedValue_constant, weightedValue_toPalette]
  norm_num only [Nat.factorial]
  nlinarith only [hs]

/-- The exact centered complete-triple polynomial on the probability
hyperplane. -/
theorem completeTriple_centered (a : ℝ) (ha : (Fintype.card V : ℝ) * a = 1)
    (y : V → ℝ) (hy : ∑ v, y v = 0) :
    weightedValue (completeTriple V).toPalette (fun v => a + y v) -
        weightedValue (completeTriple V).toPalette (fun _ => a) =
      (-3 + 6 * a) * (∑ v, y v ^ 2) + 2 * ∑ v, y v ^ 3 := by
  have hbase : (∑ _v : V, a) = 1 := by simpa using ha
  have hnew : (∑ v : V, (a + y v)) = 1 := by rw [Finset.sum_add_distrib, hbase, hy, add_zero]
  have hs : (∑ v, (a + y v) ^ 2) = (∑ _v : V, a ^ 2) + ∑ v, y v ^ 2 := by
    simp_rw [show ∀ z : ℝ, (a + z) ^ 2 = a ^ 2 + 2 * a * z + z ^ 2 by intro z; ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hy, mul_zero, add_zero]
  have hc : (∑ v, (a + y v) ^ 3) = (∑ _v : V, a ^ 3) +
      3 * a * (∑ v, y v ^ 2) + ∑ v, y v ^ 3 := by
    simp_rw [show ∀ z : ℝ, (a + z) ^ 3 = a ^ 3 + 3 * a ^ 2 * z + 3 * a * z ^ 2 + z ^ 3
      by intro z; ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hy, mul_zero, add_zero]
  rw [weightedValue_completeTriple, weightedValue_completeTriple, hbase, hnew, hs, hc]
  ring

theorem completeTriple_centered_upper (a η : ℝ)
    (ha : (Fintype.card V : ℝ) * a = 1) (y : V → ℝ) (hy : ∑ v, y v = 0)
    (hbound : ∀ v, |y v| ≤ η) :
    weightedValue (completeTriple V).toPalette (fun v => a + y v) -
        weightedValue (completeTriple V).toPalette (fun _ => a) ≤
      (-3 + 6 * a + 2 * η) * (∑ v, y v ^ 2) := by
  have hc : (∑ v, y v ^ 3) ≤ η * ∑ v, y v ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have h := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbound v)) (sq_nonneg (y v))
    nlinarith only [h]
  rw [completeTriple_centered a ha y hy]
  nlinarith only [hc]

/-- A true centered upper bound for the complement's actual polynomial. -/
theorem tripleComplement_centered_upper (S : KGraph 3 V)
    (hdeg : ∀ v, S.vertexDegree v = 3) (a η : ℝ)
    (ha : (Fintype.card V : ℝ) * a = 1) (ha0 : 0 ≤ a) (hη : 0 ≤ η)
    (y : V → ℝ) (hy : ∑ v, y v = 0) (hbound : ∀ v, |y v| ≤ η) :
    weightedValue (tripleComplement S).toPalette (fun v => a + y v) -
        weightedValue (tripleComplement S).toPalette (fun _ => a) ≤
      (-3 + 24 * a + 20 * η) * (∑ v, y v ^ 2) := by
  have hc := completeTriple_centered_upper a η ha y hy hbound
  have hs := regular_centered_lower S hdeg a η ha0 hη y hy hbound
  rw [weightedValue_tripleComplement, weightedValue_tripleComplement]
  linarith only [hc, hs]

end SingletonTransfer.Structure.NearComplete
