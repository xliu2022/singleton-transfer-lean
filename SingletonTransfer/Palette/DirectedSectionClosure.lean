module

public import SingletonTransfer.Palette.DirectedProductCrossThree
public import SingletonTransfer.Weighted.SetSections

/-! Actual coordinate sections and their ordered co-neighborhood closure. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset InjectionChannel WeightedKernel Reduced.Sampling

universe u v
variable {I : Type u} {X : Type v} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X]

theorem Independent.no_directed_coordinate_section_tuple
    {P : I → Palette 3 X} {U : Finset (I → X)} (hU : (pi P).Independent U)
    (i : I) (a : Fin 3 → X) (ha : a ∈ (P i).tuples)
    (z : Fin 3 → ({j : I // j ≠ i} → X))
    (hz : ∀ l, z l ∈ coordinateSection U i (a l))
    (he : ∀ j : {j : I // j ≠ i}, (fun l => z l j) ∈ (P j.val).tuples) : False := by
  let w (l : Fin 3) : I → X := (Equiv.piSplitAt i (fun _ : I => X)).symm (a l,z l)
  have hw : w ∈ (pi P).tuples := by
    apply mem_pi.mpr
    intro j
    by_cases hji : j = i
    · subst j
      have hf : (fun l => w l i) = a := by
        funext l
        simp only [w,Equiv.piSplitAt_symm_apply,dite_true]
      rwa [hf]
    · have hf : (fun l => w l j) = fun l => z l ⟨j,hji⟩ := by
        funext l
        simp only [w,Equiv.piSplitAt_symm_apply,hji,dite_false]
      rw [hf]
      exact he ⟨j,hji⟩
  exact hU w hw (fun l => (mem_coordinateSection U i (a l) (z l)).mp (hz l))

theorem Independent.directed_section_small_outside_closure
    {P : I → Palette 3 X} {U : Finset (I → X)} (hU : (pi P).Independent U)
    (hR : ∀ i, (P i).Rainbow) (i : I) (a b : X) {r ε τ : ℝ}
    (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hP : ∀ j, (P j).HasMinCodegree ((1-r)*Fintype.card X))
    (hn : 1 < Fintype.card X) (herr : error (Fin 1) X ≤ ε) (hu : 6*r < τ)
    (ha : τ ≤ coordinateMean (fun _ : I => uniformWeight X) (indicator U) i a)
    (hb : τ ≤ coordinateMean (fun _ : I => uniformWeight X) (indicator U) i b)
    (c : X) (hc : c ∈ (P i).directedNeighbors a b) :
    coordinateMean (fun _ : I => uniformWeight X) (indicator U) i c ≤ 8*ε^2/τ := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
  have hmass (v : X) :
      mass (piWeight (fun _ : {j : I // j ≠ i} => uniformWeight X)) (coordinateSection U i v) =
        coordinateMean (fun _ : I => uniformWeight X) (indicator U) i v :=
    mass_coordinateSection (fun _ => isProbabilityWeight_uniformWeight) U i v
  rw [← hmass]
  apply directedProduct_cross_three (fun j : {j : I // j ≠ i} => P j.val)
    (fun j => hR j.val) hr hr3 (fun j => hP j.val) (fun _ => hn) (fun _ => herr)
    (coordinateSection U i a) (coordinateSection U i b) (coordinateSection U i c) hu
    (by simpa only [hmass] using ha) (by simpa only [hmass] using hb)
  intro x hx y hy z hz he
  apply hU.no_directed_coordinate_section_tuple i ![a,b,c] ((mem_directedNeighbors _ _ _ _).mp hc)
    ![x,y,z]
  · intro l
    fin_cases l
    · exact hx
    · exact hy
    · exact hz
  · exact mem_pi.mp he

theorem HasMinCodegree.directed_closure_mass {P : Palette 3 X} {r : ℝ}
    (hP : P.HasMinCodegree ((1-r)*Fintype.card X))
    (hn : 0 < Fintype.card X) {a b : X} (hab : a ≠ b) :
    mass (uniformWeight X) (P.directedNeighbors a b)ᶜ ≤ r := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp hn
  have hdeg := hP.directedNeighbors hab
  have hmass : mass (uniformWeight X) (P.directedNeighbors a b) =
      ((P.directedNeighbors a b).card : ℝ)/Fintype.card X := by
    simp only [mass,uniformWeight,sum_const,nsmul_eq_mul,mul_one_div]
  rw [mass_compl_eq_one_sub isProbabilityWeight_uniformWeight,hmass]
  have hh := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hdeg
  linarith only [hh]

end SingletonTransfer.Palette
