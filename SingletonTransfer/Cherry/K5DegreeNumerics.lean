module

public import SingletonTransfer.Cherry.K5BicolouredWitness

/-!
# The exact scalar threshold for the bicoloured five-clique

The two conditional degree bounds a,b need only satisfy a+b<3ab. Common
upper bounds B,R on the two colour fractions therefore suffice whenever
B+R<3d, where d is the original monochromatic completion density.
-/

@[expose] public section

namespace SingletonTransfer.Cherry

open WeightedKernel Palette K5Averaging

theorem k5_degree_grid {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (h : a+b < 3*a*b) : 2 < 2*a+b := by
  have ha : (2 : ℝ)/3 < a := by
    by_contra hn
    have hnonneg : 0 ≤ b*(2-3*a) := mul_nonneg hb.le (by linarith)
    nlinarith only [h, hba, hnonneg]
  have hp : 0 < (3*a-2)*(2*a-1) := mul_pos (by linarith) (by linarith)
  by_contra hn
  have hbnd : b ≤ 2-2*a := by linarith
  have hm := mul_le_mul_of_nonneg_left hbnd (show 0 ≤ 3*a-1 by linarith)
  nlinarith only [h, hp, hm]

theorem k5_degree_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a+b < 3*a*b) : a+b < a^2+b^2+a*b := by
  have hx : (4 : ℝ)/3 < a+b := by
    by_contra hn
    have hp : 0 ≤ (a+b)*(4/3-(a+b)) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [h, hp, sq_nonneg (a-b)]
  have hp : 0 < (a+b)*(3*(a+b)-4) := mul_pos (by linarith) (by linarith)
  nlinarith only [hp, sq_nonneg (a-b)]

theorem k5_degree_fraction {B R d : ℝ} (hB : 0 < B) (hBR : B ≤ R)
    (hd : 0 < d) (h : B+R < 3*d) :
    0 < d/R ∧ d/R ≤ d/B ∧ d/B+d/R < 3*(d/B)*(d/R) := by
  have hR : 0 < R := hB.trans_le hBR
  refine ⟨div_pos hd hR, div_le_div_of_nonneg_left hd.le hB hBR, ?_⟩
  apply (mul_lt_mul_iff_right₀ (mul_pos hB hR)).mp
  have he₁ : (B*R)*(d/B+d/R) = d*(B+R) := by field_simp [hB.ne', hR.ne']; ring
  have he₂ : (B*R)*(3*(d/B)*(d/R)) = 3*d^2 := by field_simp [hB.ne', hR.ne']
  rw [he₁, he₂]
  nlinarith only [mul_lt_mul_of_pos_left h hd]

namespace BicolouredFiveModel

universe u v
variable {B : Fin 5 → Type u} {R : Fin 5 → Type v}
  [∀ i, Fintype (B i)] [∀ i, Fintype (R i)]

theorem Degrees.a_le_one {S : BicolouredFiveModel B R} {a b : ℝ}
    (h : S.Degrees a b) : a ≤ 1 := by
  obtain ⟨x, _, _⟩ := exists_pos_weight_of_le_mean (S.redProbability 0)
    (g := fun _ => 0) (c := 0) (by rw [mean_const (S.redProbability 0)])
  obtain ⟨y, _, _⟩ := exists_pos_weight_of_le_mean (S.redProbability 3)
    (g := fun _ => 0) (c := 0) (by rw [mean_const (S.redProbability 3)])
  exact (h.degree134 x y).trans (event_le_one (S.blueProbability 2) _)

theorem Degrees.b_le_one {S : BicolouredFiveModel B R} {a b : ℝ}
    (h : S.Degrees a b) : b ≤ 1 := by
  obtain ⟨x, _, _⟩ := exists_pos_weight_of_le_mean (S.blueProbability 0)
    (g := fun _ => 0) (c := 0) (by rw [mean_const (S.blueProbability 0)])
  obtain ⟨y, _, _⟩ := exists_pos_weight_of_le_mean (S.blueProbability 1)
    (g := fun _ => 0) (c := 0) (by rw [mean_const (S.blueProbability 1)])
  exact (h.degree123 x y).trans (event_le_one (S.redProbability 0) _)

theorem exists_witness_of_harmonic (S : BicolouredFiveModel B R) {a b : ℝ}
    (hdeg : S.Degrees a b) (hb : 0 < b) (hba : b ≤ a)
    (h : a+b < 3*a*b) : Nonempty S.Witness := by
  have ha : 0 < a := hb.trans_le hba
  exact S.exists_witness hdeg ha hdeg.a_le_one hb hdeg.b_le_one
    (k5_degree_grid hb hba h) (k5_degree_quadratic ha hb h)

theorem exists_witness_of_colour_upper_bounds (S : BicolouredFiveModel B R)
    {blue red d : ℝ} (hblue : 0 < blue) (horder : blue ≤ red)
    (hd : 0 < d) (hgap : blue+red < 3*d) (hdeg : S.Degrees (d/blue) (d/red)) :
    Nonempty S.Witness := by
  obtain ⟨hb, hba, h⟩ := k5_degree_fraction hblue horder hd hgap
  exact S.exists_witness_of_harmonic hdeg hb hba h

end BicolouredFiveModel
end SingletonTransfer.Cherry
