module

public import SingletonTransfer.Regularity.OriginalHostCherryDensity
public import SingletonTransfer.Regularity.ProfileSelectionFibres
public import SingletonTransfer.Regularity.RankThreeLowCompletionPairs

/-!
# Summing actual cherry label tests

A single fixed pair of input labels is a cherry test. Summing at most
`M²` such tests yields a bound for an arbitrary union of completion lines.
The sole alphabet factor multiplies the original-host error, which is
chosen after the hierarchy complexity bound.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open LocalVertices FacePartition

universe u v w
attribute [local instance] Classical.propDecidable
variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {Host : Type w} [Fintype Host] [DecidableEq Host]
  {a : ℕ → ℕ} {n : ℕ}

theorem pairFacePartition_completionBoundary_eq (P : Labeling V 2 a)
    (ha2 : 0 < a 2) (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
    (e : Face 3 I) (i : Fin 3) (z : Fin 2 → Fin (a 2)) :
    let FP := P.pairFacePartition ha2 hsurj
    FP.completionBoundary e i (Fin.insertNth i ⟨0, ha2⟩ z) =
      FP.selectProfiles e Finset.univ (Finset.univ.filter fun p => Palette.completionInputs i p = z) := by
  let FP := P.pairFacePartition ha2 hsurj
  ext x
  simp only [mem_completionBoundary, mem_selectProfiles, Finset.mem_univ,
    Finset.mem_filter, true_and]
  rw [← Palette.completionInputs_eq_iff, Palette.completionInputs_insertNth]

theorem originalHost_cherryLabel_union_count (G : KGraph 3 Host) {d η κ : ℝ}
    (hG : G.TestDense CherryDensity.tests d η) (hη : 0 ≤ η)
    (embed : Sigma V ↪ Host) (P : Labeling V 2 a)
    (ha2 : 0 < a 2) (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
    (e : Face 3 I) (i : Fin 3) (B : Finset (Fin 2 → Fin (a 2)))
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin 2)
    (hf : ∀ e, f e = fun x => OriginalHost.edgeColour G ((toEdge x).image embed))
    (herror : η * (Fintype.card Host : ℝ) ^ 3 * (a 2 : ℝ) ^ 2 ≤ κ * (n : ℝ) ^ 3) :
    let FP := P.pairFacePartition ha2 hsurj
    let A := Finset.univ.filter fun p : Fin 3 → Fin (a 2) => Palette.completionInputs i p ∈ B
    d * ((FP.selectProfiles e Finset.univ A).card : ℝ) - κ * (n : ℝ) ^ 3 ≤
      (FP.selectProfiles e (labelCell (f e) 1) A).card := by
  let FP := P.pairFacePartition ha2 hsurj
  have hpoint (z : Fin 2 → Fin (a 2)) :
      d * ((FP.selectProfiles e Finset.univ
        (Finset.univ.filter fun p => Palette.completionInputs i p = z)).card : ℝ) -
        η * (Fintype.card Host : ℝ) ^ 3 ≤
      (FP.selectProfiles e (labelCell (f e) 1)
        (Finset.univ.filter fun p => Palette.completionInputs i p = z)).card := by
    have hcount := originalHost_cherryLabel_count G hG embed FP e i (Fin.insertNth i ⟨0, ha2⟩ z)
    rw [pairFacePartition_completionBoundary_eq P ha2 hsurj e i z] at hcount
    have hedge : ((FP.selectProfiles e Finset.univ
        (Finset.univ.filter fun p => Palette.completionInputs i p = z)).filter
        fun x => (toEdge x).image embed ∈ G.edges) =
      FP.selectProfiles e (labelCell (f e) 1)
        (Finset.univ.filter fun p => Palette.completionInputs i p = z) := by
      ext x
      simp only [mem_selectProfiles, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_labelCell, hf, OriginalHost.edgeColour_eq_one]
      exact and_comm
    rwa [hedge] at hcount
  have hsumCard (Ω : Finset (LocalVertices V e.val)) :
      (∑ z ∈ B, ((FP.selectProfiles e Ω
        (Finset.univ.filter fun p => Palette.completionInputs i p = z)).card : ℝ)) =
      ((FP.selectProfiles e Ω
        (Finset.univ.filter fun p => Palette.completionInputs i p ∈ B)).card : ℝ) := by
    have h := Finset.sum_card_fiberwise_eq_card_filter Ω B
      (fun x => Palette.completionInputs i (FP.profile e x))
    simp only [selectProfiles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact_mod_cast h
  have hsum := Finset.sum_le_sum (s := B) (fun z _ => hpoint z)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    hsumCard Finset.univ, hsumCard (labelCell (f e) 1)] at hsum
  have hB : (B.card : ℝ) ≤ (a 2 : ℝ) ^ 2 := by
    exact_mod_cast (show B.card ≤ (a 2) ^ 2 by
      simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ B)
  have he : (B.card : ℝ) * (η * (Fintype.card Host : ℝ) ^ 3) ≤ κ * (n : ℝ) ^ 3 := by
    apply (mul_le_mul_of_nonneg_right hB (mul_nonneg hη (pow_nonneg (Nat.cast_nonneg _) _))).trans
    simpa only [mul_comm ((a 2 : ℝ) ^ 2)] using herror
  exact (sub_le_sub_left he _).trans hsum

end SingletonTransfer.Regularity.ComplexPartition
