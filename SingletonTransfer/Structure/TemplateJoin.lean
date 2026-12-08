module

public import SingletonTransfer.Structure.TemplateRounding

/-! The actual finite weighted join of templates, allowing repeated data indices. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Palette
open scoped BigOperators

theorem pushWeight_equiv_pullback {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (x : U → ℝ) : pushWeight e (fun v => x (e v)) = x := by
  classical
  funext u
  simp only [pushWeight, Finset.sum_filter, ← e.eq_symm_apply]
  simp

namespace FiniteWeightedTemplate

variable {k : ℕ}

def join (T : FiniteWeightedTemplate k) (q : ℕ) (b w : ℝ)
    (hb : 0 < b) (hw : 0 < w) (hmass : b + q * w = 1) : FiniteWeightedTemplate k where
  classCount := T.classCount + q
  palette := (T.palette.rootExtension q).clone finSumFinEquiv.symm
  symmetric := T.symmetric.rootExtension.clone _
  weight := Sum.elim (fun d => b * T.weight d) (fun _ : Fin q => w) ∘ finSumFinEquiv.symm
  positive := by
    intro i
    dsimp only [Function.comp_apply]
    cases finSumFinEquiv.symm i with
    | inl d => exact mul_pos hb (T.positive d)
    | inr r => exact hw
  sum_one := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp]
    exact (rootExtensionWeight_probability T.probability hb.le hw.le hmass).2

theorem profile_join (T : FiniteWeightedTemplate k) (q : ℕ) (b w : ℝ)
    (hb : 0 < b) (hw : 0 < w) (hmass : b + q * w = 1) :
    (T.join q b w hb hw hmass).profile =
      joinProfile q b w hb.le hw.le hmass T.profile := by
  have hformula := weightedHomProfile_rootExtension T.palette T.probability hb.le hw.le hmass
  funext A
  apply Subtype.ext
  have he := congrArg (fun p : HomProfile k => (p A : ℝ)) hformula
  change homDensity A.2.toPalette ((T.palette.rootExtension q).clone finSumFinEquiv.symm)
    (Sum.elim (fun d => b * T.weight d) (fun _ : Fin q => w) ∘ finSumFinEquiv.symm) = _
  have hpush : pushWeight finSumFinEquiv.symm
      (Sum.elim (fun d => b * T.weight d) (fun _ : Fin q => w) ∘ finSumFinEquiv.symm) =
        Sum.elim (fun d => b * T.weight d) (fun _ : Fin q => w) :=
    pushWeight_equiv_pullback finSumFinEquiv.symm
      (Sum.elim (fun d => b * T.weight d) (fun _ : Fin q => w))
  exact (homDensity_clone _ _ _ _).trans
    ((congrArg (homDensity A.2.toPalette (T.palette.rootExtension q)) hpush).trans he)

theorem join_profile_injective (q : ℕ) (b w : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hmass : b + q * w = 1) (T U : FiniteWeightedTemplate k) :
    (T.join q b w hb hw hmass).profile = (U.join q b w hb hw hmass).profile ↔
      T.profile = U.profile := by
  rw [profile_join, profile_join]
  exact (joinProfile_injective q b w hb hw.le hmass).eq_iff

end FiniteWeightedTemplate
end SingletonTransfer.Structure
