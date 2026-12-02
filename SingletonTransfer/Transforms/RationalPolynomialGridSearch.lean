module

public import SingletonTransfer.Transforms.RationalPolynomialGrid

/-!
# Terminating executable search for a uniform polynomial tolerance

Compactness proves that a finite rational grid certificate exists. The
algorithm searches only the decidable finite certificates, rather than
testing a statement quantified over real points or arbitrary finite hosts.
-/

@[expose] public section

namespace SingletonTransfer.RationalPolynomial

open scoped BigOperators

variable {n m l : ℕ}

noncomputable def constraintPenalty (f : Fin m → RationalPolynomial n)
    (x : Fin n → ℝ) : ℝ := ∑ i, max 0 (-(f i).evalReal x)

theorem continuous_constraintPenalty (f : Fin m → RationalPolynomial n) :
    Continuous (constraintPenalty f) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.max (f i).continuous_evalReal.neg

theorem constraints_of_penalty_nonpos (f : Fin m → RationalPolynomial n)
    {x : Fin n → ℝ} (h : constraintPenalty f x ≤ 0) :
    ∀ i, 0 ≤ (f i).evalReal x := by
  intro i
  have hi : max 0 (-(f i).evalReal x) ≤ constraintPenalty f x :=
    Finset.single_le_sum (f := fun j => max 0 (-(f j).evalReal x))
      (fun j _ => le_max_left _ _) (Finset.mem_univ i)
  have hneg := (le_max_right 0 (-(f i).evalReal x)).trans (hi.trans h)
  linarith only [hneg]

theorem exists_gridCertificate (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n)
    (hzero : ∀ x : Fin n → ℝ, x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) →
      (∀ i, 0 ≤ (f i).evalReal x) → ∀ j, 0 < (g j).evalReal x) :
    ∃ N : ℕ, GridCertificate f g N := by
  let K : Set ((Fin n → ℝ) × ℝ) :=
    Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) ×ˢ Set.Icc (0 : ℝ) 1
  let U : Set ((Fin n → ℝ) × ℝ) := {x | ∀ j, x.2 < (g j).evalReal x.1}
  let deficit (x : (Fin n → ℝ) × ℝ) := max (constraintPenalty f x.1) x.2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU : IsOpen U := by
    dsimp only [U]
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt continuous_snd ((g j).continuous_evalReal.comp continuous_fst)
  have hdef : Continuous deficit :=
    ((continuous_constraintPenalty f).comp continuous_fst).max continuous_snd
  have hzero' (x : (Fin n → ℝ) × ℝ) (hx : x ∈ K) (hf : deficit x ≤ 0) : x ∈ U := by
    obtain ⟨hpen, hw⟩ := max_le_iff.mp hf
    have hw0 : x.2 = 0 := hw.antisymm hx.2.1
    intro j
    rw [hw0]
    exact hzero x.1 hx.1 (constraints_of_penalty_nonpos f hpen) j
  obtain ⟨d, hd, hdspec⟩ := exists_uniform_compact_open_stability hK hU hdef hzero'
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd zero_lt_one
  have hδd : δ ≤ d := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let L := commonLipschitz f g
  have hL : (0 : ℝ) ≤ L := Rat.cast_nonneg.mpr (commonLipschitz_nonneg f g)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * ((m : ℝ)+1) * ((L : ℝ)+1) / δ))
  have hNR : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNpos : 0 < N := Nat.cast_pos.mp (zero_lt_one.trans hNR)
  have hNR0 : (0 : ℝ) < N := zero_lt_one.trans hNR
  have hscale : ((m : ℝ)+1) * ((L : ℝ)+1) / N < δ/2 := by
    have hquot := (le_max_right _ _).trans_lt hN
    have hmul := (div_lt_iff₀ hδ).mp hquot
    apply (div_lt_iff₀ hNR0).mpr
    nlinarith only [hmul]
  refine ⟨N, hNpos, ?_⟩
  intro a ha j
  let x : Fin n → ℝ := fun i => (gridPoint N a i : ℝ)
  have hx := gridPoint_mem hNpos a
  have hsource (i : Fin m) : -((L : ℝ)+1) / N ≤ (f i).evalReal x := by
    have h := (Rat.cast_le (K := ℝ)).mpr (ha i)
    rw [(f i).eval_cast] at h
    push_cast at h
    exact h
  have hR : 0 ≤ ((L : ℝ)+1) / N := div_nonneg (by linarith only [hL]) hNR0.le
  have hpen : constraintPenalty f x ≤ (m : ℝ) * (((L : ℝ)+1) / N) := by
    unfold constraintPenalty
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i (_hi : i ∈ Finset.univ) =>
      show max 0 (-(f i).evalReal x) ≤ ((L : ℝ)+1) / N from
        max_le hR (by have h := hsource i; rw [neg_div] at h; linarith only [h]))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hpen' : constraintPenalty f x ≤ d := by
    have hmore : (m : ℝ) * (((L : ℝ)+1) / N) ≤
        ((m : ℝ)+1) * ((L : ℝ)+1) / N := by
      have h := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ m+1 by linarith) hR
      simpa only [mul_div_assoc] using h
    exact (hpen.trans hmore).trans (hscale.le.trans ((half_le_self hδ.le).trans hδd))
  have hmargin : δ/2 < (g j).evalReal x := hdspec (x, δ/2)
    ⟨hx, ⟨(half_pos hδ).le, (half_le_self hδ.le).trans hδ1⟩⟩
    (max_le hpen' ((half_le_self hδ.le).trans hδd)) j
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [(g j).eval_cast]
  push_cast
  have hcoeff : (L : ℝ) ≤ ((m : ℝ)+1) * ((L : ℝ)+1) := by
    nlinarith only [hL, hm, mul_nonneg hm hL]
  exact (div_le_div_of_nonneg_right hcoeff hNR0.le).trans_lt (hscale.trans hmargin)

def certificateIndex (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n)
    (hzero : ∀ x : Fin n → ℝ, x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) →
      (∀ i, 0 ≤ (f i).evalReal x) → ∀ j, 0 < (g j).evalReal x) : ℕ :=
  Nat.find (exists_gridCertificate f g hzero)

theorem certificateIndex_spec (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n)
    (hzero : ∀ x : Fin n → ℝ, x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) →
      (∀ i, 0 ≤ (f i).evalReal x) → ∀ j, 0 < (g j).evalReal x) :
    GridCertificate f g (certificateIndex f g hzero) :=
  Nat.find_spec (exists_gridCertificate f g hzero)

def certificateTolerance (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n)
    (hzero : ∀ x : Fin n → ℝ, x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) →
      (∀ i, 0 ≤ (f i).evalReal x) → ∀ j, 0 < (g j).evalReal x) : ℚ :=
  1 / (certificateIndex f g hzero : ℚ)

theorem certificateTolerance_pos (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n)
    (hzero : ∀ x : Fin n → ℝ, x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) →
      (∀ i, 0 ≤ (f i).evalReal x) → ∀ j, 0 < (g j).evalReal x) :
    0 < certificateTolerance f g hzero :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (certificateIndex_spec f g hzero).1)

theorem certificateTolerance_spec (f : Fin m → RationalPolynomial n)
    (g : Fin l → RationalPolynomial n)
    (hzero : ∀ x : Fin n → ℝ, x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) →
      (∀ i, 0 ≤ (f i).evalReal x) → ∀ j, 0 < (g j).evalReal x)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1))
    (hf : ∀ i, -(certificateTolerance f g hzero : ℝ) ≤ (f i).evalReal x) :
    ∀ j, 0 < (g j).evalReal x := by
  apply (certificateIndex_spec f g hzero).sound hx
  simpa only [certificateTolerance, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hf

end SingletonTransfer.RationalPolynomial
