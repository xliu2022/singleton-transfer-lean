module

public import SingletonTransfer.Transforms.RationalPolynomialCertificate

/-!
# Finite rational grid certificates for polynomial implications

Each certificate is a finite decidable collection of rational
inequalities. Its soundness transfers the grid checks to every real
point of the unit cube, with an explicit positive tolerance.
-/

@[expose] public section

namespace SingletonTransfer.RationalPolynomial

open scoped BigOperators

variable {n m l : ℕ}

def commonLipschitz (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n) : ℚ :=
  (∑ i, (f i).lipschitz) + ∑ j, (g j).lipschitz

theorem commonLipschitz_nonneg (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n) : 0 ≤ commonLipschitz f g :=
  add_nonneg (Finset.sum_nonneg fun i _ => (f i).lipschitz_nonneg)
    (Finset.sum_nonneg fun j _ => (g j).lipschitz_nonneg)

theorem source_lipschitz_le (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n) (i : Fin m) :
    (f i).lipschitz ≤ commonLipschitz f g :=
  (Finset.single_le_sum (fun j _ => (f j).lipschitz_nonneg) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (g j).lipschitz_nonneg))

theorem target_lipschitz_le (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n) (j : Fin l) :
    (g j).lipschitz ≤ commonLipschitz f g :=
  (Finset.single_le_sum (fun i _ => (g i).lipschitz_nonneg) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (f i).lipschitz_nonneg))

def gridPoint (N : ℕ) (a : Fin n → Fin (N+1)) : Fin n → ℚ :=
  fun i => (a i).val / (N : ℚ)

theorem gridPoint_mem {N : ℕ} (hN : 0 < N) (a : Fin n → Fin (N+1)) :
    (fun i => (gridPoint N a i : ℝ)) ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro i
    simp only [gridPoint, Rat.cast_div, Rat.cast_natCast]
    positivity
  · intro i
    simp only [gridPoint, Rat.cast_div, Rat.cast_natCast]
    exact (div_le_one hNR).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ (a i).isLt))

theorem exists_grid_approx {N : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1)) :
    ∃ a : Fin n → Fin (N+1), ∀ i, |x i - (gridPoint N a i : ℝ)| ≤ 1 / (N : ℝ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfloor (i : Fin n) : ⌊(N : ℝ) * x i⌋₊ ≤ N := by
    have h : (⌊(N : ℝ) * x i⌋₊ : ℝ) ≤ N :=
      (Nat.floor_le (mul_nonneg hNR.le (hx.1 i))).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.2 i) hNR.le)
    exact_mod_cast h
  let a : Fin n → Fin (N+1) := fun i => ⟨⌊(N : ℝ)*x i⌋₊, Nat.lt_succ_of_le (hfloor i)⟩
  refine ⟨a, ?_⟩
  intro i
  have hf := Nat.floor_le (mul_nonneg hNR.le (hx.1 i))
  have hf' := Nat.lt_floor_add_one ((N : ℝ)*x i)
  have he : (gridPoint N a i : ℝ) * N = (⌊(N : ℝ)*x i⌋₊ : ℝ) := by
    simp only [gridPoint, Rat.cast_div, Rat.cast_natCast, a]
    exact div_mul_cancel₀ _ hNR.ne'
  have hle : (gridPoint N a i : ℝ) ≤ x i := by
    apply (mul_le_mul_iff_left₀ hNR).mp
    nlinarith only [he, hf]
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  apply (le_div_iff₀ hNR).mpr
  nlinarith only [he, hf']

def GridCertificate (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n) (N : ℕ) : Prop :=
  0 < N ∧ ∀ a : Fin n → Fin (N+1),
    (∀ i, -(commonLipschitz f g + 1) / (N : ℚ) ≤ (f i).evalRat (gridPoint N a)) →
      ∀ j, commonLipschitz f g / (N : ℚ) < (g j).evalRat (gridPoint N a)

instance instDecidableGridCertificate (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n) (N : ℕ) : Decidable (GridCertificate f g N) :=
  inferInstanceAs (Decidable (0 < N ∧ ∀ a : Fin n → Fin (N+1),
    (∀ i, -(commonLipschitz f g + 1) / (N : ℚ) ≤ (f i).evalRat (gridPoint N a)) →
      ∀ j, commonLipschitz f g / (N : ℚ) < (g j).evalRat (gridPoint N a)))

theorem GridCertificate.sound {f : Fin m → RationalPolynomial n}
    {g : Fin l → RationalPolynomial n} {N : ℕ} (h : GridCertificate f g N)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1))
    (hf : ∀ i, -(1 / (N : ℝ)) ≤ (f i).evalReal x) :
    ∀ j, 0 < (g j).evalReal x := by
  obtain ⟨a, ha⟩ := exists_grid_approx h.1 hx
  have hbox := gridPoint_mem h.1 a
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr h.1
  have happrox (p : RationalPolynomial n) := p.evalReal_sub_le hx hbox
    (one_div_nonneg.mpr hNR.le) ha
  have htest (i : Fin m) :
      -(commonLipschitz f g + 1) / (N : ℚ) ≤ (f i).evalRat (gridPoint N a) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [(f i).eval_cast]
    push_cast
    have hbound : ((f i).lipschitz : ℝ) * (1 / (N : ℝ)) ≤
        (commonLipschitz f g : ℝ) / N := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_right
        (show ((f i).lipschitz : ℝ) ≤ (commonLipschitz f g : ℝ) by
          exact_mod_cast source_lipschitz_le f g i) (one_div_nonneg.mpr hNR.le)
    have hdiff := (abs_le.mp ((happrox (f i)).trans hbound)).2
    have hid : -((commonLipschitz f g : ℝ) + 1) / N =
        -(commonLipschitz f g : ℝ) / N - 1 / N := by ring
    rw [hid, neg_div]
    linarith only [hf i, hdiff]
  intro j
  have hout := (Rat.cast_lt (K := ℝ)).mpr (h.2 a htest j)
  rw [(g j).eval_cast] at hout
  push_cast at hout
  have hbound : ((g j).lipschitz : ℝ) * (1 / (N : ℝ)) ≤
      (commonLipschitz f g : ℝ) / N := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_right
      (show ((g j).lipschitz : ℝ) ≤ (commonLipschitz f g : ℝ) by
        exact_mod_cast target_lipschitz_le f g j) (one_div_nonneg.mpr hNR.le)
  have hdiff := (abs_le.mp ((happrox (g j)).trans hbound)).1
  linarith only [hout, hdiff]

end SingletonTransfer.RationalPolynomial
