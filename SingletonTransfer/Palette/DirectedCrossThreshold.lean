module

public import SingletonTransfer.Palette.DirectedProductUnequalCross
public import SingletonTransfer.Palette.PositionPermutation

/-! Two small positive sections and one three-quarter section contain an actual ordered tuple. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling InjectionChannel

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem exists_directed_cross_tuple (P : ∀ i, Palette 3 (V i))
    (hR : ∀ i, (P i).Rainbow) {r ε : ℝ}
    (hr : 0 < r) (hr16 : r ≤ 1/16) (hε : 0 ≤ ε) (hεr : ε ≤ 16*r^2)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card (V i)))
    (hn : ∀ i, 1 < Fintype.card (V i)) (herr : ∀ i, error (Fin 1) (V i) ≤ ε)
    (A B C : Finset (∀ i, V i))
    (hA : 128*r^2 < mass (piWeight (fun i => uniformWeight (V i))) A)
    (hB : 128*r^2 < mass (piWeight (fun i => uniformWeight (V i))) B)
    (hC : 3/4 ≤ mass (piWeight (fun i => uniformWeight (V i))) C) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, ![x,y,z] ∈ (pi P).tuples := by
  classical
  by_contra! hnone
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let Q (i : I) := (P i).permutePositions σ
  let μ := piWeight (fun i => uniformWeight (V i))
  let ell := 128*r^2
  have hell : 0 < ell := by dsimp only [ell]; positivity
  have hellsmall : ell ≤ 3/4 := by
    have hh := pow_le_pow_left₀ hr.le hr16 2
    dsimp only [ell]
    norm_num at hh
    linarith only [hh]
  have hAp : 0 < mass μ A := hell.trans hA
  have hCp : 0 < mass μ C := (by norm_num : (0 : ℝ) < 3/4).trans_le hC
  have hproduct : 36*r^2 < mass μ A*mass μ C := by
    have ha := mul_lt_mul_of_pos_right hA (by norm_num : (0 : ℝ) < 3/4)
    have hc := mul_le_mul_of_nonneg_left hC hAp.le
    nlinarith only [ha,hc,sq_nonneg r]
  have hcross : ∀ x ∈ A, ∀ z ∈ C, ∀ y ∈ B, ![x,z,y] ∉ (pi Q).tuples := by
    intro x hx z hz y hy htuple
    apply hnone x hx y hy z hz
    apply mem_pi.mpr
    intro i
    have hi := (mem_permutePositions (P i) σ _).mp ((mem_pi.mp htuple) i)
    have he : (fun j => ![x,z,y] j i) ∘ σ.symm = fun j => ![x,y,z] j i := by
      funext j
      fin_cases j <;> simp [σ,Equiv.swap_apply_def]
    rwa [he] at hi
  have hbound := directedProduct_cross_unequal Q (fun i => (hR i).permutePositions σ)
    hr (by linarith only [hr16]) (fun i => (hP i).permutePositions σ) hn herr
    A C B hAp hCp hproduct hcross
  have hdA : 4*ε^2/mass μ A ≤ 4*ε^2/ell :=
    div_le_div_of_nonneg_left (by positivity) hell hA.le
  have hdC : 4*ε^2/mass μ C ≤ 4*ε^2/ell :=
    div_le_div_of_nonneg_left (by positivity) hell (hellsmall.trans hC)
  have hε' : ε ≤ ell/8 := by dsimp only [ell]; linarith only [hεr]
  have hsq := pow_le_pow_left₀ hε hε' 2
  have hsmall : 8*ε^2/ell ≤ ell/8 := by
    apply (div_le_iff₀ hell).mpr
    nlinarith only [hsq]
  change mass μ B ≤ 4*ε^2/mass μ A+4*ε^2/mass μ C at hbound
  have he : 4*ε^2/ell+4*ε^2/ell = 8*ε^2/ell := by ring
  nlinarith only [hbound,hdA,hdC,he,hsmall,hB,hell]

end SingletonTransfer.Palette
