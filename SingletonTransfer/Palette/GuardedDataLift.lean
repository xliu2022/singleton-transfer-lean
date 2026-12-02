module

public import SingletonTransfer.Palette.GuardedJoinSections
public import SingletonTransfer.Theorems.SelectorSampling

/-! An actual forbidden copy in one coordinate lifts into the data class when every root sum is small. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z y
variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} {X : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  {κ : Type z} {C : κ → Type y} {R : Type*} [Fintype R] [DecidableEq R]
  {F : ∀ a, Palette 3 (C a)} {E : ∀ i, Palette 3 (V i)} {T : ℕ}

theorem JoinPartition.not_all_guarded_root_sums_small
    (H : JoinPartition F (pi E) R) (g : ∀ i, X i → V i) (j : I)
    {a : κ} [Fintype (C a)] [Nonempty (C a)] (hF : (F a).Rainbow)
    (f : Embedding (F a) (E j))
    {ν : ∀ i, (Fin T → X i) → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → IsCompleteTuple ((E i).clone (g i)) t)
    (hmarg : ∀ i p x, (∑ t, if t p = x then ν i t else 0) = uniformWeight (X i) x)
    (hT : 2*Fintype.card (C a) ≤ T) {δ : ℝ}
    (hδ : (Fintype.card (C a) : ℝ)*δ < 1/2)
    (hsmall : ∀ v, (∑ l, H.guardRootMass g j l (f v)) ≤ δ) : False := by
  classical
  let B (v : C a) := univ.filter (fun z => H.color (guardedPoint g j (f v) z) ≠ none)
  let bad := univ.biUnion B
  have hmass (v : C a) :
      mass (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (X i.val))) (B v) ≤ δ := by
    rw [← H.guardRootMass_sum_eq_bad g j (f v)]
    exact hsmall v
  have hbad : mass (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (X i.val))) bad < 1/2 := by
    have hu := mass_biUnion_le (isProbabilityWeight_pi
      (fun _ : {i : I // i ≠ j} => isProbabilityWeight_uniformWeight)).1 univ B
    have hs := Finset.sum_le_sum (s := (univ : Finset (C a))) (fun v _ => hmass v)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    exact (hu.trans hs).trans_lt hδ
  obtain ⟨w,hw,hgood⟩ := exists_complete_profiles_avoiding
    (fun i : {i : I // i ≠ j} => (E i.val).clone (g i.val))
    (fun i => hν i.val) (fun i => hcomplete i.val) (fun i => hmarg i.val)
    (Fintype.card_pos) hT bad hbad
  let e : C a ≃ Fin (Fintype.card (C a)) := Fintype.equivFin (C a)
  let lift : Embedding (F a) (pi E) := {
    toFun v := guardedPoint g j (f v) (w (e v))
    injective := by
      intro v v' hv
      apply f.injective
      have hh := congrArg (fun z => z j) hv
      simpa only [guardedPoint,Equiv.piSplitAt_symm_apply,dite_true] using hh
    map_tuple := by
      intro t ht
      apply mem_pi.mpr
      intro i
      change (fun l => guardedPoint g j (f (t l)) (w (e (t l))) i) ∈ (E i).tuples
      by_cases hij : i = j
      · subst i
        have he : (fun l => guardedPoint g j (f (t l)) (w (e (t l))) j) = f ∘ t := by
          funext l
          simp only [guardedPoint,Equiv.piSplitAt_symm_apply,dite_true,Function.comp_apply]
        rw [he]
        exact f.map_tuple t ht
      · have he : (fun l => guardedPoint g j (f (t l)) (w (e (t l))) i) =
            fun l => g i (w (e (t l)) ⟨i,hij⟩) := by
          funext l
          simp only [guardedPoint,Equiv.piSplitAt_symm_apply,hij,dite_false]
        rw [he]
        exact mem_clone.mp (hw ⟨i,hij⟩ ⟨e ∘ t,e.injective.comp (hF t ht)⟩) }
  obtain ⟨v,hv⟩ := H.data_free a lift
  apply hgood (e v)
  apply mem_biUnion.mpr
  refine ⟨v,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact hv

end SingletonTransfer.Palette
