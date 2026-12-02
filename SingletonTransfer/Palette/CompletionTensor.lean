module

public import SingletonTransfer.Palette.CompletionDegree
public import SingletonTransfer.Regularity.ProductStepDegree

/-! All-input palette codegrees are the exact tensor completion means. -/

@[expose] public section

namespace SingletonTransfer.Palette

open WeightedKernel Regularity TestSystem

universe u
variable {k : ℕ} {C : Type u} [Fintype C]

theorem CompletionDegreeAtLeast.tensorCompletion {P : Palette k C} {μ : C → ℝ} {d : ℝ}
    (hP : P.CompletionDegreeAtLeast μ d) :
    TensorCompletionAtLeast (fun _ : Fin k => μ) (indicator P.tuples) d := by
  intro i x
  have h := hP i (fun j => x j.val)
  rw [← mean_indicator] at h
  have he (c : C) : completeTuple i (fun j => x j.val) c = Function.update x i c := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [completeTuple_free,Function.update_self]
    · simp only [completeTuple,hj,dite_false,Function.update_of_ne hj]
  have hp (c : C) : indicator (P.completionSet i (fun j => x j.val)) c =
      indicator P.tuples (Function.update x i c) := by
    have hmem : c ∈ P.completionSet i (fun j => x j.val) ↔ Function.update x i c ∈ P.tuples := by
      rw [mem_completionSet P i (fun j => x j.val) c,he c]
    by_cases hc : Function.update x i c ∈ P.tuples
    · simp only [indicator,ite_eq_left hc,ite_eq_left (hmem.mpr hc)]
    · simp only [indicator,ite_eq_right hc,ite_eq_right (fun hm => hc (hmem.mp hm))]
  exact h.trans_eq (congrArg (mean μ) (funext hp))

end SingletonTransfer.Palette
