module

public import SingletonTransfer.Cherry.LinkInfluence
public import SingletonTransfer.Cherry.LinkMean
public import SingletonTransfer.Probability.FiniteBoundedDifferences

/-! Conditional and unconditional exponential lower tails for every actual link rectangle. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Cherry
open scoped BigOperators

universe u
variable {n : ℕ} {C : Type u} [Fintype C] [DecidableEq C]

theorem fixStar_cherryLink_centred_tail (P : Palette 3 C) {μ : C → ℝ}
    (hμ : IsProbabilityWeight μ) (hn : 0 < n) (v : Fin n)
    (a : Face 2 (Fin n) → C) (A B : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    let ω := piWeight (fun _ : Face 2 (Fin n) => μ)
    let f := fun x : Face 2 (Fin n) → C =>
      (((P.graphOfFaceColours (fixStar v a x)).cherryLink v A B).card : ℝ)
    mean ω (fun x => if f x-mean ω f ≤ -(ε*(n : ℝ)^2/2) then 1 else 0) ≤
      Real.exp (-(ε^2/8)*(n : ℝ)^2) := by
  intro ω f
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB : 0 < (4 : ℝ)*(n : ℝ)^2 := by positivity
  have hsum : (∑ _q : Face 2 (Fin n), (2 : ℝ)^2) ≤ (4 : ℝ)*(n : ℝ)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Face.card,Fintype.card_fin,nsmul_eq_mul]
    have hchoose : (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
    nlinarith only [hchoose]
  have hbudget : ((4 : ℝ)*(n : ℝ)^2)⁻¹*(∑ _q : Face 2 (Fin n), (2 : ℝ)^2) ≤ 1 := by
    calc
      _ ≤ ((4 : ℝ)*(n : ℝ)^2)⁻¹*((4 : ℝ)*(n : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hchange (q : Face 2 (Fin n)) (x : Face 2 (Fin n) → C) (c : C) :
      |f x-f (Function.update x q c)| ≤ 2 :=
    fixStar_cherryLink_bounded_difference P v a x q c A B
  have ht := Probability.bounded_differences_lower_tail_weighted μ hμ f (fun _ => 2)
    hchange (ε*(n : ℝ)^2/2) ((4 : ℝ)*(n : ℝ)^2)⁻¹ (by positivity) hbudget
  have hexp : -2*(ε*(n : ℝ)^2/2)^2*((4 : ℝ)*(n : ℝ)^2)⁻¹ =
      -(ε^2/8)*(n : ℝ)^2 := by
    field_simp
    ring
  rw [hexp] at ht
  simpa only [ω,mean,piWeight,mul_ite,mul_one,mul_zero,one_mul,zero_mul,mul_comm] using ht

theorem fixStar_cherryLink_bad_mass_le (P : Palette 3 C) {μ : C → ℝ}
    (hμ : IsProbabilityWeight μ) (hn : 0 < n) {d ε : ℝ}
    (hd1 : d ≤ 1) (hP : P.CompletionDegreeAtLeast μ d) (hε : 0 ≤ ε)
    (hcollision : 3*(n : ℝ) ≤ ε*(n : ℝ)^2/2)
    (v : Fin n) (a : Face 2 (Fin n) → C) (A B : Finset (Fin n)) :
    mean (piWeight (fun _ : Face 2 (Fin n) => μ)) (fun x =>
      if (((P.graphOfFaceColours (fixStar v a x)).cherryLink v A B).card : ℝ) <
        d*(A.card : ℝ)*B.card-ε*(n : ℝ)^2 then 1 else 0) ≤
      Real.exp (-(ε^2/8)*(n : ℝ)^2) := by
  classical
  let ω := piWeight (fun _ : Face 2 (Fin n) => μ)
  let f := fun x : Face 2 (Fin n) → C =>
    (((P.graphOfFaceColours (fixStar v a x)).cherryLink v A B).card : ℝ)
  have hω : IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ : Face 2 (Fin n) => hμ)
  have hmean : d*(A.card : ℝ)*B.card-3*(n : ℝ) ≤ mean ω f := by
    simpa only [Fintype.card_fin] using mean_fixStar_cherryLink_lower P hμ hd1 hP v a A B
  have hpoint (x : Face 2 (Fin n) → C) :
      (if f x < d*(A.card : ℝ)*B.card-ε*(n : ℝ)^2 then (1 : ℝ) else 0) ≤
        if f x-mean ω f ≤ -(ε*(n : ℝ)^2/2) then 1 else 0 := by
    by_cases hx : f x < d*(A.card : ℝ)*B.card-ε*(n : ℝ)^2
    · have hy : f x-mean ω f ≤ -(ε*(n : ℝ)^2/2) := by linarith only [hx,hmean,hcollision]
      rw [ite_eq_left hx,ite_eq_left hy]
    · rw [ite_eq_right hx]
      split_ifs <;> norm_num
  exact (mean_mono hω.1 hpoint).trans (fixStar_cherryLink_centred_tail P hμ hn v a A B hε)

theorem cherryLink_bad_mass_le (P : Palette 3 C) {μ : C → ℝ}
    (hμ : IsProbabilityWeight μ) (hn : 0 < n) {d ε : ℝ}
    (hd1 : d ≤ 1) (hP : P.CompletionDegreeAtLeast μ d) (hε : 0 ≤ ε)
    (hcollision : 3*(n : ℝ) ≤ ε*(n : ℝ)^2/2)
    (v : Fin n) (A B : Finset (Fin n)) :
    mean (piWeight (fun _ : Face 2 (Fin n) => μ)) (fun x =>
      if (((P.graphOfFaceColours x).cherryLink v A B).card : ℝ) <
        d*(A.card : ℝ)*B.card-ε*(n : ℝ)^2 then 1 else 0) ≤
      Real.exp (-(ε^2/8)*(n : ℝ)^2) := by
  classical
  let ω := piWeight (fun _ : Face 2 (Fin n) => μ)
  have hω : IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ : Face 2 (Fin n) => hμ)
  rw [← mean_maskSample_mixture (fun _ : Face 2 (Fin n) => μ)
    (fun _ => hμ) (starFaces v)]
  calc
    _ ≤ mean ω (fun _ => Real.exp (-(ε^2/8)*(n : ℝ)^2)) := by
      apply mean_mono hω.1
      intro a
      exact fixStar_cherryLink_bad_mass_le P hμ hn hd1 hP hε hcollision v a A B
    _ = _ := mean_const hω _

end SingletonTransfer.Palette
