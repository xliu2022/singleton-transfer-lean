module

public import SingletonTransfer.Palette.DirectedAnchoredLinks
public import SingletonTransfer.Palette.CoordinateDegreeSections

/-! Original directed completion minima imply the exact uniform fixed-color degree bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem Finset Reduced.Sampling
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

def sectionNeighbors (P : Palette 3 V) (s : Fin 3) (x y : V) : Finset V :=
  univ.filter fun z => Fin.insertNth s x ![y,z] ∈ P.tuples

theorem sectionNeighbors_zero (P : Palette 3 V) (x y : V) :
    P.sectionNeighbors 0 x y = P.completionPairSet 2 ![x,y] := by
  ext z
  simp only [sectionNeighbors,mem_filter,mem_univ,true_and,completionPairSet,
    mem_completionSet,completeTuple_pair_last]
  have he : Fin.insertNth (0 : Fin 3) x ![y,z] = ![x,y,z] := by
    funext j
    fin_cases j <;> rfl
  rw [he]

theorem sectionNeighbors_one (P : Palette 3 V) (x y : V) :
    P.sectionNeighbors 1 x y = P.completionPairSet 2 ![y,x] := by
  ext z
  simp only [sectionNeighbors,mem_filter,mem_univ,true_and,completionPairSet,
    mem_completionSet,completeTuple_pair_last]
  have he : Fin.insertNth (1 : Fin 3) x ![y,z] = ![y,x,z] := by
    funext j
    fin_cases j <;> rfl
  rw [he]

theorem sectionNeighbors_two (P : Palette 3 V) (x y : V) :
    P.sectionNeighbors 2 x y = P.completionPairSet 1 ![y,x] := by
  ext z
  simp only [sectionNeighbors,mem_filter,mem_univ,true_and,completionPairSet,
    mem_completionSet,completeTuple_pair_middle]
  have he : Fin.insertNth (2 : Fin 3) x ![y,z] = ![y,z,x] := by
    funext j
    fin_cases j <;> rfl
  rw [he]

theorem HasMinCodegree.sectionNeighbors {P : Palette 3 V} {d : ℝ}
    (hP : P.HasMinCodegree d) (s : Fin 3) {x y : V} (hxy : x ≠ y) :
    d ≤ ((P.sectionNeighbors s x y).card : ℝ) := by
  fin_cases s
  · change d ≤ ((P.sectionNeighbors 0 x y).card : ℝ)
    rw [sectionNeighbors_zero P x y]
    exact hP 2 _ (((injective_pair_iff x y).mpr hxy).comp
      (finSuccAboveEquiv (2 : Fin 3)).symm.injective)
  · change d ≤ ((P.sectionNeighbors 1 x y).card : ℝ)
    rw [sectionNeighbors_one P x y]
    exact hP 2 _ (((injective_pair_iff y x).mpr hxy.symm).comp
      (finSuccAboveEquiv (2 : Fin 3)).symm.injective)
  · change d ≤ ((P.sectionNeighbors 2 x y).card : ℝ)
    rw [sectionNeighbors_two P x y]
    exact hP 1 _ (((injective_pair_iff y x).mpr hxy.symm).comp
      (finSuccAboveEquiv (1 : Fin 3)).symm.injective)

theorem conditionalDegree_uniform_section_sum (P : Palette 3 V) (s : Fin 3) (x : V) :
    conditionalDegree P (uniformWeight V) s x =
      (∑ y, ((P.sectionNeighbors s x y).card : ℝ))/(Fintype.card V : ℝ)^2 := by
  rw [conditionalDegree_three_eq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [sectionNeighbors,Finset.card_filter,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : Fin.insertNth s x ![y,z] ∈ P.tuples <;>
    simp [hz,uniformWeight,pow_two]

theorem HasMinCodegree.conditionalDegree_uniform_lower {P : Palette 3 V} {d : ℝ}
    (hP : P.HasMinCodegree d) (s : Fin 3) (x : V) :
    d*((Fintype.card V : ℝ)-1)/(Fintype.card V : ℝ)^2 ≤
      conditionalDegree P (uniformWeight V) s x := by
  classical
  have hterm (y : V) : (if y = x then 0 else d) ≤ ((P.sectionNeighbors s x y).card : ℝ) := by
    by_cases hy : y = x
    · simp only [hy,ite_true]
      exact Nat.cast_nonneg _
    · simp only [hy,ite_false]
      exact hP.sectionNeighbors s (Ne.symm hy)
  have hsum := Finset.sum_le_sum (s := univ) (fun y _ => hterm y)
  have hcount : (∑ y : V, if y = x then (0 : ℝ) else d) = d*((Fintype.card V : ℝ)-1) := by
    rw [← Finset.sum_erase_add _ _ (mem_univ x)]
    simp only [ite_true,add_zero]
    rw [Finset.sum_congr rfl (fun y hy => ite_eq_right_iff.mpr
      (fun he => ((mem_erase.mp hy).1 he).elim))]
    rw [Finset.sum_const,card_erase_of_mem (mem_univ x),card_univ,nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩),Nat.cast_one]
    ring
  rw [hcount] at hsum
  rw [conditionalDegree_uniform_section_sum]
  exact div_le_div_of_nonneg_right hsum (sq_nonneg _)

theorem HasMinCodegree.coordinateDegree_uniform {P : Palette 3 V} {r : ℝ}
    (hP : P.HasMinCodegree ((1-r)*Fintype.card V)) (hr : 0 ≤ r)
    (hn : 0 < Fintype.card V) :
    P.CoordinateDegreeAtLeast (uniformWeight V) (1-r-1/Fintype.card V) := by
  intro s x _
  have hnR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have h := hP.conditionalDegree_uniform_lower s x
  have he : ((1-r)*Fintype.card V)*((Fintype.card V : ℝ)-1)/(Fintype.card V : ℝ)^2 =
      (1-r)*(1-1/Fintype.card V) := by
    field_simp
  rw [he] at h
  have hc : 0 ≤ r/Fintype.card V := div_nonneg hr hnR.le
  apply le_trans _ h
  have he' : (1-r)*(1-1/Fintype.card V) = 1-r-1/Fintype.card V+r/Fintype.card V := by ring
  rw [he']
  linarith only [hc]

end SingletonTransfer.Palette
