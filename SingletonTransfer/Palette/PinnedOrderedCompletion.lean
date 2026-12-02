module

public import SingletonTransfer.Palette.OrderedTwoCompletion
public import SingletonTransfer.Weighted.PrescribedRetainedAvoidance
public import SingletonTransfer.Weighted.PuncturedNeighborhood
public import SingletonTransfer.Weighted.SupportedCoupling

/-! Actual ordered completion laws after arbitrary distinct positions are pinned.
Both free coordinates use a genuine directed link; a fixed coordinate causes
only the original one-sided completion deficit. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open PrescribedInjection Finset WeightedKernel Reduced.Sampling

universe u
variable {k : ℕ} {X : Type u} [Fintype X] [DecidableEq X] {S : Finset (Fin k)}
attribute [local instance] Classical.propDecidable

def pinnedOrderedCompletion (P : Palette k X) (a : S ↪ X) (p q : Fin k)
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) (x y : X) : Prop :=
  P.orderedCompletion p q (retainedValues a (twoRest p q) b) x y

theorem exists_pinned_ordered_completion (P : Palette k X) (hR : P.Rainbow) {r : ℝ}
    (hP : P.HasMinCodegree ((1-r)*Fintype.card X)) (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hn : k ≤ Fintype.card X) (a : S ↪ X) (p q : Fin k) (hpq : p ≠ q)
    (hnot : ¬ (p ∈ S ∧ q ∈ S))
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) :
    ∃ μ ν : X → ℝ, IsProbabilityWeight μ ∧ IsProbabilityWeight ν ∧
      WeightedChannel.MixingCoupling μ ν (P.pinnedOrderedCompletion a p q b) (3*r) ∧
      (∀ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        mean (conditionalLaw a p (twoRest p q) b) f ≤ mean μ f+(if q ∈ S then r else 0)) ∧
      (∀ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        mean (conditionalLaw a q (twoRest p q) b) f ≤ mean ν f+(if p ∈ S then r else 0)) := by
  have hnpos : 0 < Fintype.card X := (Nat.zero_lt_of_lt p.isLt).trans_le hn
  have hr1 : r < 1 := by linarith only [hr3]
  let A := assembleRetained a (twoRest p q) b
  let α := retainedValues a (twoRest p q) b
  have hprob (N : Finset X) (hN : (1-r)*Fintype.card X ≤ (N.card : ℝ)) :
      IsProbabilityWeight (pushWeight (Subtype.val : N → X) (uniformWeight N)) := by
    have hNpos : 0 < N.card := by
      have hpos := mul_pos (sub_pos.mpr hr1) (Nat.cast_pos.mpr hnpos)
      exact_mod_cast hpos.trans_le hN
    let instN : Nonempty N := nonempty_coe_sort.mpr (card_pos.mp hNpos)
    exact isProbabilityWeight_uniformWeight.pushWeight _
  by_cases hp : p ∈ S
  · have hq : q ∉ S := fun hq => hnot ⟨hp,hq⟩
    let N := P.orderedCompletionSet p q α (a ⟨p,hp⟩)
    have hx : a ⟨p,hp⟩ ∉ Set.range (α : twoRest p q → X) :=
      fixed_not_range_retained a (twoRest p q) b ⟨p,hp⟩ (left_not_mem_twoRest p q)
    have hcard := hP.orderedCompletionSet p q α hx
    have havoid (y : X) (hy : y ∈ N) : y ∉ Set.range (A : (S ∪ twoRest p q : Finset (Fin k)) → X) := by
      intro he
      obtain hfixed | hretained := (range_assembleRetained_one_fixed a hp hq b y).mp he
      · exact (hR.orderedCompletion_avoids hpq α hy).1 hfixed
      · exact (hR.orderedCompletion_avoids hpq α hy).2 hretained
    let μ := pointWeight (a ⟨p,hp⟩)
    let ν := pushWeight (Subtype.val : N → X) (uniformWeight N)
    have hμ : IsProbabilityWeight μ := isProbabilityWeight_pointWeight _
    have hν : IsProbabilityWeight ν := hprob N hcard
    refine ⟨μ,ν,hμ,hν,WeightedChannel.MixingCoupling.constant hμ hν (3*r) ?_,?_,?_⟩
    · intro x y hx' hy
      have hxval : x = a ⟨p,hp⟩ := by
        by_contra hh
        exact hx' (ite_eq_right hh)
      obtain ⟨z,rfl⟩ := WeightedChannel.exists_preimage_of_pushWeight_ne_zero
        (Subtype.val : N → X) (uniformWeight N) y hy
      change P.orderedCompletion p q α x z.val
      rw [hxval]
      exact (mem_orderedCompletionSet P hpq α _ _).mp z.property
    · intro f _
      simp only [conditionalLaw,hp,dite_true,hq,ite_false,μ,add_zero,le_refl]
    · intro f hf
      rw [conditionalLaw,dite_eq_right hq,mean_pushWeight,ite_eq_left hp]
      exact (mean_freeVal_le_uniform_subset A N havoid hnpos hr1 hcard f hf).trans_eq (by
        dsimp only [ν]
        rw [mean_pushWeight]
        rfl)
  · by_cases hq : q ∈ S
    · let N := P.orderedCompletionSet q p (swapAnchor α) (a ⟨q,hq⟩)
      have hy : a ⟨q,hq⟩ ∉ Set.range (α : twoRest p q → X) :=
        fixed_not_range_retained a (twoRest p q) b ⟨q,hq⟩ (right_not_mem_twoRest p q)
      have hy' : a ⟨q,hq⟩ ∉ Set.range (swapAnchor α : twoRest q p → X) :=
        fun he => hy ((range_swapAnchor α _).mp he)
      have hcard := hP.orderedCompletionSet q p (swapAnchor α) hy'
      have havoid (x : X) (hx : x ∈ N) : x ∉ Set.range (A : (S ∪ twoRest p q : Finset (Fin k)) → X) := by
        intro he
        obtain hfixed | hretained := (range_assembleRetained_right_fixed a hp hq b x).mp he
        · exact (hR.orderedCompletion_avoids hpq.symm (swapAnchor α) hx).1 hfixed
        · exact (hR.orderedCompletion_avoids hpq.symm (swapAnchor α) hx).2
            ((range_swapAnchor α x).mpr hretained)
      let μ := pushWeight (Subtype.val : N → X) (uniformWeight N)
      let ν := pointWeight (a ⟨q,hq⟩)
      have hμ : IsProbabilityWeight μ := hprob N hcard
      have hν : IsProbabilityWeight ν := isProbabilityWeight_pointWeight _
      refine ⟨μ,ν,hμ,hν,WeightedChannel.MixingCoupling.constant hμ hν (3*r) ?_,?_,?_⟩
      · intro x y hx hy''
        have hyval : y = a ⟨q,hq⟩ := by
          by_contra hh
          exact hy'' (ite_eq_right hh)
        obtain ⟨z,rfl⟩ := WeightedChannel.exists_preimage_of_pushWeight_ne_zero
          (Subtype.val : N → X) (uniformWeight N) x hx
        change P.orderedCompletion p q α z.val y
        rw [hyval,← orderedCompletion_swap P hpq α]
        exact (mem_orderedCompletionSet P hpq.symm (swapAnchor α) _ _).mp z.property
      · intro f hf
        rw [conditionalLaw,dite_eq_right hp,mean_pushWeight,ite_eq_left hq]
        exact (mean_freeVal_le_uniform_subset A N havoid hnpos hr1 hcard f hf).trans_eq (by
          dsimp only [μ]
          rw [mean_pushWeight]
          rfl)
      · intro f _
        simp only [conditionalLaw,hq,dite_true,hp,ite_false,ν,add_zero,le_refl]
    · have hsize : (S ∪ twoRest p q).card+2 = k := by
        rw [union_twoRest_of_free hp hq]
        simpa only [Fintype.card_fin] using card_twoRest_add_two hpq
      let instFree : Nonempty (FreeVal A) := Fintype.card_pos_iff.mp (by
        rw [card_freeVal]
        omega)
      let e : FreeVal A ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
      let μ := pushWeight e (uniformWeight (FreeVal A))
      have hμ : IsProbabilityWeight μ := isProbabilityWeight_uniformWeight.pushWeight e
      have hA := range_assembleRetained_two_free a hp hq b
      obtain ⟨K,hpos,hsupp,hstat,hbound⟩ := hP.exists_orderedCompletion_kernel hR hr hr3 A hpq α hA
      refine ⟨μ,μ,hμ,hμ,?_,?_,?_⟩
      · apply WeightedChannel.MixingCoupling.of_embeddings e e
          isProbabilityWeight_uniformWeight isProbabilityWeight_uniformWeight K hpos hstat hbound
        intro x y hK
        by_contra h
        exact hK (hsupp y x h)
      · intro f _
        simp only [conditionalLaw,hp,dite_false,hq,ite_false,add_zero]
        exact le_rfl
      · intro f _
        simp only [conditionalLaw,hq,dite_false,hp,ite_false,add_zero]
        exact le_rfl

end SingletonTransfer.Palette
