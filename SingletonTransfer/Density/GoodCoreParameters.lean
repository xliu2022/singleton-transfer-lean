module

public import SingletonTransfer.Density.GoodCoreCounts

/-! # Positive good-core density from a fixed density of actual core copies -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open TestSystem

universe u

variable {s : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

theorem exists_good_core_count_parameters
    (C : KGraph (s + 1) B) (R : Finset (Face s B)) (hs : 0 < s)
    (hlinear : ∀ Y ∈ R, ∀ Z ∈ R, Y ≠ Z → (Y.val ∩ Z.val).card ≤ 1)
    (hcore : ∀ e ∈ C.edges, ∀ Y ∈ R, (e ∩ Y.val).card ≤ 1)
    {d c α : ℝ} (hcd : c < d) (hd : d ≤ 1) (hα : 0 < α) :
    ∃ η a : ℝ, 0 < η ∧ 0 < a ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph (s + 1) (Fin n),
        ∀ tests : TestSystem (s + 1), ∀ f₀ : Fin (s + 1),
          Avoids tests f₀ → CoversOthers tests f₀ → G.TestDense tests d η →
          α * (n : ℝ) ^ Fintype.card B ≤ ((embeddingFunctions C G).card : ℝ) →
          a * (n : ℝ) ^ Fintype.card B ≤ (goodCoreFunctions C R G c).card := by
  have hc : c < 1 := hcd.trans_le hd
  let p := (d - c) / (1 - c)
  have hp : 0 < p := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hc)
  let a := p ^ R.card * α / 2
  have ha : 0 < a := div_pos (mul_pos (pow_pos hp _) hα) (by norm_num)
  let η := (1 - c) * (a / (2 * ((R.card : ℝ) + 1)))
  have hη : 0 < η := mul_pos (sub_pos.mpr hc) (div_pos ha (by positivity))
  have hratio : η / (1 - c) = a / (2 * ((R.card : ℝ) + 1)) := by
    unfold η
    rw [mul_div_cancel_left₀ _ (ne_of_gt (sub_pos.mpr hc))]
  have herror : (R.card : ℝ) * (η / (1 - c)) ≤ a / 2 := by
    rw [hratio, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((R.card : ℝ) + 1))).mpr
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (((Fintype.card B).choose 2 : ℝ) / (a / 2))
  refine ⟨η, a, hη, ha, max N 1, by omega, ?_⟩
  intro n hn G tests f₀ hf₀ hcover hG hcopies
  have hnpos : 0 < n := by omega
  have hcollision : ((Fintype.card B).choose 2 : ℝ) / n ≤ a / 2 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
    have h := (div_lt_iff₀ (half_pos ha)).mp
      (hN.trans_le (Nat.cast_le.mpr ((Nat.le_max_left _ _).trans hn)))
    simpa only [mul_comm] using h.le
  have hcoef : a ≤ p ^ R.card * α - (R.card : ℝ) * (η / (1 - c)) -
      ((Fintype.card B).choose 2 : ℝ) / n := by
    have htwice : 2 * a = p ^ R.card * α := by unfold a; ring
    linarith only [htwice, herror, hcollision]
  exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans
    (goodCoreFunctions_count_lower C R hs hlinear hcore G hnpos hG f₀ hf₀ hcover
      hc hcd.le hd hη.le hcopies)

end SingletonTransfer.KGraph
