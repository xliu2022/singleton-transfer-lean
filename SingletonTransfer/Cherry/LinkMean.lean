module

public import SingletonTransfer.Cherry.StarColours
public import SingletonTransfer.Density.CherryLinks
public import SingletonTransfer.Hypergraph.TripleCollisions
public import SingletonTransfer.Weighted.BoxMean

/-! Every rectangular link has the expected completion density after its centre star is fixed. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Cherry
open scoped BigOperators

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [LinearOrder V]
  [Fintype C] [DecidableEq C]

theorem mean_fixStar_cherryLink_lower (P : Palette 3 C) {μ : C → ℝ}
    (hμ : IsProbabilityWeight μ) {d : ℝ} (hd1 : d ≤ 1)
    (hP : P.CompletionDegreeAtLeast μ d) (v : V) (a : Face 2 V → C) (A B : Finset V) :
    d*(A.card : ℝ)*B.card-3*(Fintype.card V : ℝ) ≤
      mean (piWeight (fun _ : Face 2 V => μ)) (fun x =>
        (((P.graphOfFaceColours (fixStar v a x)).cherryLink v A B).card : ℝ)) := by
  classical
  let ω := piWeight (fun _ : Face 2 V => μ)
  have hω : IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ : Face 2 V => hμ)
  have hpoint (ab : V × V) :
      d-(if Function.Injective (tripleTuple v ab) then (0 : ℝ) else 1) ≤
        mean ω (fun x => indicator (P.graphOfFaceColours (fixStar v a x)).toPalette.tuples
          (tripleTuple v ab)) := by
    by_cases hi : Function.Injective (tripleTuple v ab)
    · rw [ite_eq_left hi,sub_zero]
      exact mean_fixStar_edge_lower P hμ hP v a _ hi rfl
    · rw [ite_eq_right hi]
      exact (sub_nonpos.mpr hd1).trans (mean_nonneg hω.1 (fun x => by
        unfold indicator
        split_ifs <;> norm_num))
  have hsum := Finset.sum_le_sum (s := A ×ˢ B) (fun ab _ => hpoint ab)
  have hleft : (∑ ab ∈ A ×ˢ B,
      (d-(if Function.Injective (tripleTuple v ab) then (0 : ℝ) else 1))) =
      d*(A.card : ℝ)*B.card-
        (∑ ab ∈ A ×ˢ B, if Function.Injective (tripleTuple v ab) then (0 : ℝ) else 1) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_product,nsmul_eq_mul,Nat.cast_mul]
    ring
  have hright : (∑ ab ∈ A ×ˢ B, mean ω (fun x =>
      indicator (P.graphOfFaceColours (fixStar v a x)).toPalette.tuples (tripleTuple v ab))) =
      mean ω (fun x => (((P.graphOfFaceColours (fixStar v a x)).cherryLink v A B).card : ℝ)) := by
    simp_rw [KGraph.cherryLink_card_eq_sum]
    simp only [mean,Finset.mul_sum]
    exact Finset.sum_comm
  rw [hleft,hright] at hsum
  exact (sub_le_sub_left (triple_slice_collision_sum_le v A B) _).trans hsum

end SingletonTransfer.Palette
