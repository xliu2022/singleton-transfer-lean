module

public import SingletonTransfer.Palette.CompletionDegree

/-! Exact finite completion counts in relabelled and induced directed relations. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem Finset

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

theorem card_completionSet_clone_equiv (P : Palette k V) (e : W ≃ V) (f : Fin k)
    (x : OtherPositions f → W) :
    ((P.clone e).completionSet f x).card = (P.completionSet f (e ∘ x)).card := by
  classical
  rw [completionSet_clone]
  apply card_bij (fun w _ => e w)
  · intro w hw
    exact (mem_filter.mp hw).2
  · intro w _ z _ h
    exact e.injective h
  · intro v hv
    exact ⟨e.symm v,mem_filter.mpr ⟨mem_univ _,by simpa only [e.apply_symm_apply] using hv⟩,
      e.apply_symm_apply v⟩

theorem HasMinCodegree.cloneEquiv {P : Palette k V} {d : ℝ}
    (hP : P.HasMinCodegree d) (e : W ≃ V) : (P.clone e).HasMinCodegree d := by
  intro f x hx
  rw [card_completionSet_clone_equiv]
  exact hP f (e ∘ x) (e.injective.comp hx)

omit [Fintype W] in
theorem card_completionSet_induce (P : Palette k V) (S : Finset V) (f : Fin k)
    (x : OtherPositions f → S) :
    ((P.induce S).completionSet f x).card = (P.completionSet f (Subtype.val ∘ x) ∩ S).card := by
  classical
  change ((P.clone Subtype.val).completionSet f x).card = _
  rw [completionSet_clone]
  apply card_bij (fun w _ => w.val)
  · intro w hw
    exact mem_inter.mpr ⟨(mem_filter.mp hw).2,w.property⟩
  · intro w _ z _ h
    exact Subtype.ext h
  · intro v hv
    exact ⟨⟨v,(mem_inter.mp hv).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hv).1⟩,rfl⟩

omit [Fintype W] in
theorem HasMinCodegree.induce {P : Palette k V} {d : ℝ} (hP : P.HasMinCodegree d)
    (S : Finset V) : (P.induce S).HasMinCodegree (d+S.card-Fintype.card V) := by
  classical
  intro f x hx
  have hd := hP f (Subtype.val ∘ x) (Subtype.val_injective.comp hx)
  let C := P.completionSet f (Subtype.val ∘ x)
  have hcard : C.card+S.card ≤ (C ∩ S).card+Fintype.card V := by
    have he := card_union_add_card_inter C S
    have hu := card_le_univ (C ∪ S)
    omega
  have hcardR : (C.card : ℝ)+S.card ≤ (C ∩ S).card+Fintype.card V := by
    exact_mod_cast hcard
  rw [card_completionSet_induce]
  change d+(S.card : ℝ)-Fintype.card V ≤ ((C ∩ S).card : ℝ)
  linarith only [hcardR,hd]

end SingletonTransfer.Palette
