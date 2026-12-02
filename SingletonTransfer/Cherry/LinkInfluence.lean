module

public import SingletonTransfer.Cherry.StarColours
public import SingletonTransfer.Density.CherryLinks
public import SingletonTransfer.Hypergraph.TripleCollisions
public import SingletonTransfer.Density.FaceInfluence

/-! With the centre star fixed, one remaining pair color affects at most two ordered link pairs. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Cherry
open scoped BigOperators

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype C] in
theorem cherryLink_update_card_abs_le_two (P : Palette 3 C) (χ : Face 2 V → C)
    (v : V) (q : Face 2 V) (hq : v ∉ q.val) (A B : Finset V) (c : C) :
    |(((P.graphOfFaceColours χ).cherryLink v A B).card : ℝ) -
      ((P.graphOfFaceColours (Function.update χ q c)).cherryLink v A B).card| ≤ 2 := by
  let G := P.graphOfFaceColours χ
  let H := P.graphOfFaceColours (Function.update χ q c)
  have hpoint (ab : V × V) :
      |indicator G.toPalette.tuples (tripleTuple v ab) -
        indicator H.toPalette.tuples (tripleTuple v ab)| ≤ indicator q.pairOrientations ab := by
    by_cases hab : ab ∈ q.pairOrientations
    · rw [show indicator q.pairOrientations ab = 1 from ite_eq_left hab]
      unfold indicator
      split_ifs <;> norm_num
    · have hsame : tripleTuple v ab ∈ H.toPalette.tuples ↔
          tripleTuple v ab ∈ G.toPalette.tuples := by
        by_cases hinj : Function.Injective (tripleTuple v ab)
        · have hs : ¬ q.val ⊆ KGraph.tupleEdge (tripleTuple v ab) := by
            intro hs
            rcases ab with ⟨a,b⟩
            rw [tripleTuple_edge] at hs
            exact hab (q.mem_pairOrientations_of_subset v a b hq hs)
          simp only [KGraph.mem_toPalette,G,H]
          exact faceColours_update_edge_iff P χ q c _ (KGraph.tupleEdge_card _ hinj) hs
        · exact iff_of_false (fun h => hinj (H.toPalette_rainbow _ h))
            (fun h => hinj (G.toPalette_rainbow _ h))
      have he : indicator H.toPalette.tuples (tripleTuple v ab) =
          indicator G.toPalette.tuples (tripleTuple v ab) := by
        by_cases hx : tripleTuple v ab ∈ G.toPalette.tuples
        · simp only [indicator,ite_eq_left hx,ite_eq_left (hsame.mpr hx)]
        · simp only [indicator,ite_eq_right hx,ite_eq_right (fun h => hx (hsame.mp h))]
      rw [he,sub_self,abs_zero,indicator,ite_eq_right hab]
  rw [KGraph.cherryLink_card_eq_sum,KGraph.cherryLink_card_eq_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ ab ∈ A ×ˢ B, |indicator G.toPalette.tuples (tripleTuple v ab) -
        indicator H.toPalette.tuples (tripleTuple v ab)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ab ∈ A ×ˢ B, indicator q.pairOrientations ab := Finset.sum_le_sum fun ab _ => hpoint ab
    _ ≤ ∑ ab : V × V, indicator q.pairOrientations ab :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ab _ _ => by
        unfold indicator; split_ifs <;> norm_num)
    _ = (q.pairOrientations.card : ℝ) := by simp [indicator]
    _ ≤ 2 := by exact_mod_cast q.card_pairOrientations_le

omit [Fintype C] in
theorem fixStar_cherryLink_bounded_difference (P : Palette 3 C) (v : V)
    (a x : Face 2 V → C) (q : Face 2 V) (c : C) (A B : Finset V) :
    |(((P.graphOfFaceColours (fixStar v a x)).cherryLink v A B).card : ℝ) -
      ((P.graphOfFaceColours (fixStar v a (Function.update x q c))).cherryLink v A B).card| ≤ 2 := by
  by_cases hq : v ∈ q.val
  · have he : fixStar v a (Function.update x q c) = fixStar v a x :=
      maskSample_update_inside (starFaces v) a x q ((mem_starFaces v q).mpr hq) c
    rw [he,sub_self,abs_zero]
    norm_num
  · have he : fixStar v a (Function.update x q c) = Function.update (fixStar v a x) q c :=
      maskSample_update_outside (starFaces v) a x q (by simpa only [mem_starFaces] using hq) c
    rw [he]
    exact cherryLink_update_card_abs_le_two P (fixStar v a x) v q hq A B c

end SingletonTransfer.Palette
