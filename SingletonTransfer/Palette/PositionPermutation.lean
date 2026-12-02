module

public import SingletonTransfer.Palette.CompletionDegree

/-! Permuting the named positions preserves every ordered completion minimum. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem Finset

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def permutePositions (P : Palette k V) (σ : Equiv.Perm (Fin k)) : Palette k V where
  tuples := P.tuples.image (fun t => t ∘ σ)

omit [Fintype V] in
@[simp] theorem mem_permutePositions (P : Palette k V) (σ : Equiv.Perm (Fin k)) (t : Fin k → V) :
    t ∈ (P.permutePositions σ).tuples ↔ t ∘ σ.symm ∈ P.tuples := by
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hs
  · intro ht
    refine Finset.mem_image.mpr ⟨t ∘ σ.symm,ht,?_⟩
    simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

omit [Fintype V] in
theorem Rainbow.permutePositions {P : Palette k V} (hP : P.Rainbow) (σ : Equiv.Perm (Fin k)) :
    (P.permutePositions σ).Rainbow := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  exact (hP s hs).comp σ.injective

def otherPositionsPerm (σ : Equiv.Perm (Fin k)) (f : Fin k) :
    OtherPositions (σ f) ≃ OtherPositions f where
  toFun j := ⟨σ.symm j.val,fun h => j.property (by simpa using congrArg σ h)⟩
  invFun j := ⟨σ j.val,fun h => j.property (σ.injective h)⟩
  left_inv j := Subtype.ext (σ.apply_symm_apply j.val)
  right_inv j := Subtype.ext (σ.symm_apply_apply j.val)

omit [Fintype V] [DecidableEq V] in
theorem completeTuple_permutePositions (σ : Equiv.Perm (Fin k)) (f : Fin k)
    (x : OtherPositions f → V) (v : V) :
    completeTuple f x v ∘ σ.symm = completeTuple (σ f) (x ∘ otherPositionsPerm σ f) v := by
  funext j
  by_cases hj : j = σ f
  · subst j
    simp only [Function.comp_apply,Equiv.symm_apply_apply,completeTuple_free]
  · have hjs : σ.symm j ≠ f := fun h => hj (by simpa using congrArg σ h)
    simp only [Function.comp_apply,completeTuple,hj,hjs,dite_false,otherPositionsPerm,
      Equiv.coe_fn_mk]

theorem completionSet_permutePositions (P : Palette k V) (σ : Equiv.Perm (Fin k))
    (f : Fin k) (x : OtherPositions f → V) :
    (P.permutePositions σ).completionSet f x =
      P.completionSet (σ f) (x ∘ otherPositionsPerm σ f) := by
  ext v
  simp only [mem_completionSet,mem_permutePositions,completeTuple_permutePositions]

theorem HasMinCodegree.permutePositions {P : Palette k V} {d : ℝ}
    (hP : P.HasMinCodegree d) (σ : Equiv.Perm (Fin k)) :
    (P.permutePositions σ).HasMinCodegree d := by
  intro f x hx
  rw [completionSet_permutePositions]
  exact hP (σ f) _ (hx.comp (otherPositionsPerm σ f).injective)

end SingletonTransfer.Palette
