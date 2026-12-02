module

public import SingletonTransfer.Transforms.TernaryPolynomialConditions

/-! # Exact semantics of the rational ternary input and output arrays -/

@[expose] public section

namespace SingletonTransfer.TernaryPolynomial

open scoped BigOperators
open RationalPolynomial

theorem outputs_iff (q : ℕ) (κ ζ e : ℚ) (x : Fin (q+4) → ℝ)
    (hphi : ternaryRootDegree q ((s q).evalReal x) = phi q 3 ((a q).evalReal x)) :
    (∀ j, 0 < (outputs q κ ζ e j).evalReal x) ↔
      TernaryRootRepairConditions q (κ : ℝ) (ζ : ℝ) (e : ℝ)
        ((a q).evalReal x) (fun i => (root q i).evalReal x)
        ((z q).evalReal x) ((error q).evalReal x) := by
  unfold outputs outputCount TernaryRootRepairConditions
  simp only [forall_append_values (fun p : Poly q => 0 < p.evalReal x)]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    and_true, evalReal_sub, evalReal_mul, evalReal_add, evalReal_pow, evalReal_const,
    evalReal_one, eval_mass, eval_mixedAvailable, eval_rootDegree, eval_rootAvailable,
    hphi, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, sub_pos]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇, h₈⟩
    exact ⟨h₁, h₂, h₄, h₃, h₅, (forall_fin_pair _).mp h₆, (forall_fin_pair _).mp h₇, h₈⟩
  · rintro ⟨h₁, h₂, h₄, h₃, h₅, h₆, h₇, h₈⟩
    exact ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, (forall_fin_pair _).mpr h₆,
      (forall_fin_pair _).mpr h₇, h₈⟩

theorem inputs_nonneg_iff (q : ℕ) (κ : ℚ) (x : Fin (q+4) → ℝ) :
    (∀ i, 0 ≤ (inputs q κ i).evalReal x) ↔
      ((a q).evalReal x ≤ 1-(κ : ℝ)) ∧
      (∑ i, (root q i).evalReal x) ≤ 1 ∧
      ternaryDegreeGap q ((a q).evalReal x) ((s q).evalReal x) = 0 ∧
      ternaryRootDegree q ((s q).evalReal x) ≤
        ternaryRootDegree q (∑ i, (root q i).evalReal x) ∧
      ternaryRootDegree q ((s q).evalReal x) ≤
        1 - (∑ i, (root q i).evalReal x ^ 2) -
          (1-(a q).evalReal x) * (1-∑ i, (root q i).evalReal x)^2 ∧
      (z q).evalReal x ≤ 0 ∧ (error q).evalReal x ≤ 0 := by
  simp only [inputs, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, and_true, evalReal_sub, evalReal_neg,
    evalReal_one, evalReal_mul, evalReal_pow, evalReal_const,
    eval_mass, eval_squares, eval_rootDegree, eval_gap, sub_nonneg, neg_nonneg]
  constructor
  · rintro ⟨ha, hm, hg, hng, hr, hd, hz, he⟩
    exact ⟨ha, hm, le_antisymm hng hg, hr, hd, hz, he⟩
  · rintro ⟨ha, hm, hg, hr, hd, hz, he⟩
    exact ⟨ha, hm, hg.ge, hg.le, hr, hd, hz, he⟩

theorem zero_inputs_imply_outputs (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e)
    (x : Fin (q+4) → ℝ)
    (hx : x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1))
    (hf : ∀ i, 0 ≤ (inputs q κ i).evalReal x) :
    ∀ j, 0 < (outputs q κ ζ e j).evalReal x := by
  obtain ⟨haκ, hmass, hcross, hroot, hdata, hz, hε⟩ := (inputs_nonneg_iff q κ x).mp hf
  have ha : (a q).evalReal x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx.1 _, hx.2 _⟩
  have hs : (s q).evalReal x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx.1 _, hx.2 _⟩
  have hv : (fun i => (root q i).evalReal x) ∈
      Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) :=
    ⟨fun _ => hx.1 _, fun _ => hx.2 _⟩
  have hz0 : (z q).evalReal x = 0 := hz.antisymm (hx.1 _)
  have hε0 : (error q).evalReal x = 0 := hε.antisymm (hx.1 _)
  have hphi := (ternary_degrees_eq_phi_at_crossing q hq ha.2 hs hcross).1
  apply (outputs_iff q κ ζ e x hphi).mpr
  have hmassdomain : (((a q).evalReal x, (s q).evalReal x,
      fun i => (root q i).evalReal x), (z q).evalReal x, (error q).evalReal x) ∈
      ternaryRepairDomain q (κ : ℝ) :=
    ⟨⟨⟨ha, hs, hv, hcross, hmass⟩, haκ⟩,
      ⟨hx.1 _, hx.2 _⟩, ⟨hx.1 _, hx.2 _⟩⟩
  apply ternaryRepairConditions_of_deficit_nonpos q hq
    (Rat.cast_pos.mpr hκ) (Rat.cast_pos.mpr hζ) (Rat.cast_pos.mpr he) hmassdomain
  apply max_le
  · apply max_le
    · change phi q 3 ((a q).evalReal x) -
        ternaryRootDegree q (∑ i, (root q i).evalReal x) ≤ 0
      rw [← hphi]
      exact sub_nonpos.mpr hroot
    · change phi q 3 ((a q).evalReal x) -
        (1 - (∑ i, (root q i).evalReal x ^ 2) -
          (1-(a q).evalReal x)*(1-∑ i, (root q i).evalReal x)^2) ≤ 0
      rw [← hphi]
      exact sub_nonpos.mpr hdata
  · change max ((z q).evalReal x) ((error q).evalReal x) ≤ 0
    rw [hz0, hε0]
    norm_num

end SingletonTransfer.TernaryPolynomial
