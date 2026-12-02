module

public import SingletonTransfer.Transforms.TernaryPolynomialConditions

/-! # Actual near-optimal mass vectors satisfy the certified inputs -/

@[expose] public section

namespace SingletonTransfer.TernaryPolynomial

open scoped BigOperators
open RationalPolynomial

def point {q : ℕ} (v : Fin q → ℝ) (density crossing removed loss : ℝ) : Fin (q+4) → ℝ :=
  Fin.append v ![density, crossing, removed, loss]

@[simp] theorem eval_root_point {q : ℕ} (v : Fin q → ℝ) (density crossing removed loss : ℝ)
    (i : Fin q) : (root q i).evalReal (point v density crossing removed loss) = v i := by
  change point v density crossing removed loss (i.castAdd 4) = v i
  exact Fin.append_left _ _ _

@[simp] theorem eval_a_point {q : ℕ} (v : Fin q → ℝ) (density crossing removed loss : ℝ) :
    (a q).evalReal (point v density crossing removed loss) = density := by
  change point v density crossing removed loss (Fin.natAdd q 0) = density
  rw [point, Fin.append_right]
  rfl

@[simp] theorem eval_s_point {q : ℕ} (v : Fin q → ℝ) (density crossing removed loss : ℝ) :
    (s q).evalReal (point v density crossing removed loss) = crossing := by
  change point v density crossing removed loss (Fin.natAdd q 1) = crossing
  rw [point, Fin.append_right]
  rfl

@[simp] theorem eval_z_point {q : ℕ} (v : Fin q → ℝ) (density crossing removed loss : ℝ) :
    (z q).evalReal (point v density crossing removed loss) = removed := by
  change point v density crossing removed loss (Fin.natAdd q 2) = removed
  rw [point, Fin.append_right]
  rfl

@[simp] theorem eval_error_point {q : ℕ} (v : Fin q → ℝ) (density crossing removed loss : ℝ) :
    (error q).evalReal (point v density crossing removed loss) = loss := by
  change point v density crossing removed loss (Fin.natAdd q 3) = loss
  rw [point, Fin.append_right]
  rfl

theorem point_mem {q : ℕ} {v : Fin q → ℝ} {density crossing removed loss : ℝ}
    (hv : v ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1))
    (hd : density ∈ Set.Icc (0 : ℝ) 1) (hs : crossing ∈ Set.Icc (0 : ℝ) 1)
    (hz : removed ∈ Set.Icc (0 : ℝ) 1) (he : loss ∈ Set.Icc (0 : ℝ) 1) :
    point v density crossing removed loss ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) := by
  change (∀ i, 0 ≤ point v density crossing removed loss i) ∧
    (∀ i, point v density crossing removed loss i ≤ 1)
  simp only [point, forall_append_values (fun y : ℝ => 0 ≤ y),
    forall_append_values (fun y : ℝ => y ≤ 1)]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    and_true]
  exact ⟨⟨hv.1, hd.1, hs.1, hz.1, he.1⟩, ⟨hv.2, hd.2, hs.2, hz.2, he.2⟩⟩

theorem inputs_lowerBound (q : ℕ) (κ : ℚ) (v : Fin q → ℝ)
    {density crossing removed loss δ : ℝ} (hδ : 0 ≤ δ)
    (hd : density ≤ 1-(κ : ℝ)) (hm : (∑ i, v i) ≤ 1)
    (hc : ternaryDegreeGap q density crossing = 0)
    (hphi : ternaryRootDegree q crossing = phi q 3 density)
    (hz : removed ≤ δ) (he : loss ≤ δ)
    (hroot : phi q 3 density - loss ≤ ternaryRootDegree q (∑ i, v i))
    (hdata : phi q 3 density - loss ≤
      1-(∑ i, v i^2)-(1-density)*(1-∑ i, v i)^2) :
    ∀ i, -δ ≤ (inputs q κ i).evalReal (point v density crossing removed loss) := by
  simp only [inputs, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, and_true, evalReal_sub, evalReal_neg,
    evalReal_one, evalReal_mul, evalReal_pow, evalReal_const,
    eval_mass, eval_squares, eval_rootDegree, eval_gap,
    eval_a_point, eval_s_point, eval_z_point, eval_error_point, eval_root_point,
    hc, neg_zero, hphi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith only [hδ, hd, hm, hz, he, hroot, hdata]

end SingletonTransfer.TernaryPolynomial
