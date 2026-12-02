module

public import SingletonTransfer.Palette.ManyDirectedHeavyPins
public import SingletonTransfer.Palette.OrderedHeavyPins
public import SingletonTransfer.Palette.DirectedSectionClosure

/-! A genuine co-neighborhood cylinder for every sufficiently large directed independent set. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling InjectionChannel

universe u
variable {X : Type u} [Fintype X] [DecidableEq X] {t : ℕ}

theorem Independent.exists_directed_closure_cylinder
    {P : Fin t → Palette 3 X} {U : Finset (Fin t → X)}
    (hU : (pi P).Independent U) (hR : ∀ i, (P i).Rainbow) {r ε s₀ τ ξ : ℝ}
    (hr : 0 < r) (hrsmall : 3*r ≤ 1/4) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hrt : r < τ/8)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card X))
    (hnk : 12 ≤ Fintype.card X) (herr : error (Fin 1) X ≤ ε)
    (hlarge : 1024*(3*r)^2 ≤ s₀) (hsmall : ε ≤ s₀/16)
    (hthreshold : τ ≤ (1/64 : ℝ)*(s₀/(3*r))^(3/2 : ℝ))
    (hdelete : s₀+3/(Fintype.card X : ℝ) ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U)
    (hpinerror : 6/(Fintype.card X : ℝ) ≤ τ/4)
    (hpinbudget : 2*(6/(Fintype.card X : ℝ))^2/(τ/4)^2 <
      τ-6/(Fintype.card X : ℝ)-6/(Fintype.card X : ℝ))
    (hclosurebudget : 8*ε^2/τ ≤ ξ) :
    ∃ (i : Fin t) (a b : X), a ≠ b ∧
      τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i a ∧
      τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i b ∧
      mass (uniformWeight X) ((P i).directedNeighbors a b)ᶜ ≤ r ∧
      ∀ c, c ∉ ((P i).directedNeighbors a b)ᶜ →
        coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i c ≤ ξ := by
  have hn : 0 < Fintype.card X := by omega
  have hn1 : 1 < Fintype.card X := by omega
  have hr3 : r ≤ 1/3 := by linarith only [hrsmall]
  obtain ⟨pins,hpins⟩ := hU.exists_many_directed_heavy_pins hR hr hrsmall hε hτ hP hn1 herr
    hlarge hsmall hthreshold hdelete
  obtain ⟨i,hi⟩ := hU.ordered_heavy_pins_one_coordinate (by norm_num) hR hP hr hr3 hτ hrt
    hn (by norm_num; exact hnk) pins hpins (by norm_num; exact hpinerror)
    (by norm_num; exact hpinbudget)
  have hab : (pins 0).2 ≠ (pins 1).2 := by
    intro he
    have hh := pins.injective (Prod.ext ((hi 0).trans (hi 1).symm) he)
    norm_num at hh
  have ha : τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X)
      (indicator U) i (pins 0).2 := by
    have h := hpins 0
    rw [hi 0] at h
    exact h
  have hb : τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X)
      (indicator U) i (pins 1).2 := by
    have h := hpins 1
    rw [hi 1] at h
    exact h
  refine ⟨i,(pins 0).2,(pins 1).2,hab,ha,hb,(hP i).directed_closure_mass hn hab,?_⟩
  intro c hc
  exact (hU.directed_section_small_outside_closure hR i _ _ hr hr3 hP hn1 herr
    (by linarith only [hrt,hr]) ha hb c
    (by simpa only [Finset.mem_compl,not_not] using hc)).trans hclosurebudget

end SingletonTransfer.Palette
