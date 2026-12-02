module

public import SingletonTransfer.Weighted.InjectionRestriction

/-! Exact restriction marginals for any injectively named finite list of positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open Finset WeightedKernel Reduced.Sampling

universe u v w
attribute [local instance] Classical.propDecidable
variable {P : Type u} {I : Type w} {X : Type v}
  [Fintype P] [Fintype I] [Fintype X] [DecidableEq P] [DecidableEq X]

def positionImage (e : I ↪ P) : Finset P := univ.image e

def positionImageEquiv (e : I ↪ P) : I ≃ positionImage e :=
  Equiv.ofBijective (fun i => ⟨e i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro i j hij
      exact e.injective (congrArg Subtype.val hij)
    · intro p
      obtain ⟨i,_,hi⟩ := mem_image.mp p.property
      exact ⟨i,Subtype.ext hi⟩)

omit [Fintype P] in
@[simp] theorem positionImageEquiv_val (e : I ↪ P) (i : I) :
    (positionImageEquiv e i).val = e i := rfl

def retainedReindex (e : I ↪ P) : (positionImage e ↪ X) ≃ (I ↪ X) :=
  Equiv.embeddingCongr (positionImageEquiv e).symm (Equiv.refl X)

omit [Fintype P] [Fintype X] [DecidableEq X] in
theorem retainedReindex_retain (e : I ↪ P) (f : P ↪ X) :
    retainedReindex e (retain (positionImage e) f) = e.trans f := by
  apply Function.Embedding.ext
  intro i
  rfl

theorem mean_restrict_embedding (e : I ↪ P) (hPX : Fintype.card P ≤ Fintype.card X)
    (f : (I ↪ X) → ℝ) :
    mean (uniformWeight (P ↪ X)) (fun g => f (e.trans g)) =
      mean (uniformWeight (I ↪ X)) f := by
  calc
    _ = mean (uniformWeight (P ↪ X))
        (fun g => f (retainedReindex e (retain (positionImage e) g))) := by
      simp_rw [retainedReindex_retain]
    _ = mean (uniformWeight (positionImage e ↪ X)) (fun g => f (retainedReindex e g)) :=
      mean_retain (positionImage e) hPX (fun g => f (retainedReindex e g))
    _ = _ := mean_uniform_equiv (retainedReindex e) f

end SingletonTransfer.PrescribedInjection
