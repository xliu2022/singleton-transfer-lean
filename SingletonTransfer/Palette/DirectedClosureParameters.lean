module

public import SingletonTransfer.Palette.DirectedProductClosure
public import SingletonTransfer.Weighted.ClosureSamplingBudget

/-! The directed closure order is chosen before the number of factors and every input relation. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling InjectionChannel

universe u

theorem exists_directed_closure_order {σ r τ ξ : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hrsmall : 3*r ≤ 1/4) (hrσ : r ≤ σ/18432) (hrt : r < τ/8)
    (hthreshold : τ ≤ (1/64 : ℝ)*(σ/6)^(3/2 : ℝ)) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [Fintype X] [DecidableEq X] (t : ℕ), N ≤ Fintype.card X →
      ∀ (P : Fin t → Palette 3 X) (U : Finset (Fin t → X)),
      (∀ i, (P i).Rainbow) →
      (∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card X)) →
      (pi P).Independent U → σ*r ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U →
      ∃ (i : Fin t) (a b : X), a ≠ b ∧
        τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i a ∧
        τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i b ∧
        mass (uniformWeight X) ((P i).directedNeighbors a b)ᶜ ≤ r ∧
        ∀ c, c ∉ ((P i).directedNeighbors a b)ᶜ →
          coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i c ≤ ξ := by
  let s := σ*r/2
  have hs : 0 < s := by dsimp only [s]; positivity
  have hlarge : 1024*(3*r)^2 ≤ s := by
    have hh := mul_le_mul_of_nonneg_right hrσ hr.le
    dsimp only [s]
    nlinarith only [hh]
  have hthreshold' : τ ≤ (1/64 : ℝ)*(s/(3*r))^(3/2 : ℝ) := by
    have he : s/(3*r) = σ/6 := by
      dsimp only [s]
      field_simp
      ring
    rwa [he]
  obtain ⟨e,he,hbudget⟩ := exists_closure_sampling_tolerance 0 hs hτ hξ
  have he' : 0 < min e (s/16) := lt_min he (by positivity)
  obtain ⟨N,hN,hNlarge,hNerror⟩ := exists_uniform_sampling_order 3 he'
  refine ⟨N,hN,?_⟩
  intro X instFin instDec t hn P U hR hP hU hmass
  let δ : ℝ := 6/Fintype.card X
  obtain ⟨hδ0,hδe⟩ := hNerror (Fintype.card X) hn
  norm_num only [Nat.cast_ofNat,mul_one] at hδ0 hδe
  have hδe' : δ ≤ min e (s/16) := by norm_num at hδe ⊢; exact hδe
  have hδ0' : 0 ≤ δ := by positivity
  have hδs : δ ≤ s/16 := (le_min_iff.mp hδe').2
  obtain ⟨hδs',_,_,hpinerror,hpinbudget,hclosurebudget⟩ :=
    hbudget δ hδ0' (le_min_iff.mp hδe').1
  have hnk : 12 ≤ Fintype.card X := by omega
  have herr : error (Fin 1) X ≤ δ := by
    have hh := error_le_two_card_div (X := X)
      (show Fintype.card (Fin 1) < Fintype.card X by simpa using (show 1 < Fintype.card X by omega))
      (show 2*Fintype.card (Fin 1) ≤ Fintype.card X by simpa using (show 2 ≤ Fintype.card X by omega))
    apply hh.trans
    simp only [Fintype.card_fin,Nat.cast_one,mul_one]
    exact div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 6) (Nat.cast_nonneg _)
  have hdelete : s+3/(Fintype.card X : ℝ) ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U := by
    have he : δ = 2*(3/(Fintype.card X : ℝ)) := by dsimp only [δ]; ring
    rw [he] at hδs'
    dsimp only [s] at hδs' ⊢
    linarith only [hmass,hδs',show 0 ≤ 3/(Fintype.card X : ℝ) by positivity]
  exact hU.exists_directed_closure_cylinder hR hr hrsmall hδ0' hτ hrt hP hnk herr
    hlarge hδs hthreshold' hdelete hpinerror (by simpa using hpinbudget)
    (by norm_num at hclosurebudget; linarith only [hclosurebudget,hδ0'])

end SingletonTransfer.Palette
