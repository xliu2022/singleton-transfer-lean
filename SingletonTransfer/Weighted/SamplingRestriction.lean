module

public import SingletonTransfer.Weighted.FixedSampling

/-!
# Restricting and permuting a fixed-coordinate experiment

Restriction to an injective list of coordinates either keeps the prescribed
coordinate or gives an unconditioned independent sample. Permuting coordinates
preserves the fixed experiment after moving its distinguished position.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe v w
variable {I : Type v} {X : Type w} [Fintype I] [DecidableEq I] [Fintype X]

theorem sum_fixedWeight_mul_not_mem {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (C : Finset (I → X)) (i : I) (x : X) :
    (∑ t, fixedWeight μ i x t * (if t ∈ C then 0 else 1)) =
      1 - fixedSuccess μ C i x := by
  classical
  have hc : fixedSuccess μ C i x =
      ∑ t, fixedWeight μ i x t * (if t ∈ C then 1 else 0) := by
    simp [fixedSuccess, mul_ite, Finset.sum_ite_mem]
  have hs : (∑ t, fixedWeight μ i x t * (if t ∈ C then 0 else 1)) +
      fixedSuccess μ C i x = 1 := by
    rw [hc, ← Finset.sum_add_distrib]
    calc
      _ = ∑ t, fixedWeight μ i x t := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t ∈ C <;> simp [ht]
      _ = 1 := (isProbabilityWeight_fixedWeight hμ i x).2
  linarith

omit [DecidableEq I] [Fintype X] in
theorem fixedWeight_comp (μ : X → ℝ) (σ : Equiv.Perm I) (i : I) (x : X) (t : I → X) :
    fixedWeight μ i x (t ∘ σ) = fixedWeight μ (σ i) x t := by
  classical
  have hp : (∏ j ∈ Finset.univ.erase i, μ (t (σ j))) =
      ∏ j ∈ Finset.univ.erase (σ i), μ (t j) := by
    apply Finset.prod_bij (fun j _ => σ j)
    · intro j hj
      simpa only [Finset.mem_erase, Finset.mem_univ, and_true, σ.injective.ne_iff] using hj
    · intro a _ b _ hab
      exact σ.injective hab
    · intro b hb
      refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
      intro he
      exact hb (by simpa only [σ.apply_symm_apply] using congrArg σ he)
    · intro j _
      rfl
  simp only [fixedWeight, Function.comp_apply, hp]

theorem fixedSuccess_comp {μ : X → ℝ} (C : Finset (I → X))
    (hC : ∀ (σ : Equiv.Perm I) t, t ∈ C → t ∘ σ ∈ C)
    (σ : Equiv.Perm I) (i : I) (x : X) :
    fixedSuccess μ C i x = fixedSuccess μ C (σ i) x := by
  classical
  have hm (t : I → X) : t ∘ σ ∈ C ↔ t ∈ C := by
    constructor
    · intro ht
      simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
        hC σ.symm (t ∘ σ) ht
    · exact hC σ t
  let E : (I → X) ≃ (I → X) := Equiv.arrowCongr σ.symm (Equiv.refl X)
  calc
    fixedSuccess μ C i x = ∑ t, if t ∈ C then fixedWeight μ i x t else 0 := by
      simp [fixedSuccess, Finset.sum_ite_mem]
    _ = ∑ t, if t ∘ σ ∈ C then fixedWeight μ i x (t ∘ σ) else 0 := by
      exact (E.sum_comp (fun t => if t ∈ C then fixedWeight μ i x t else 0)).symm
    _ = ∑ t, if t ∈ C then fixedWeight μ (σ i) x t else 0 := by
      simp only [hm, fixedWeight_comp]
    _ = fixedSuccess μ C (σ i) x := by simp [fixedSuccess, Finset.sum_ite_mem]

theorem fixedSuccess_eq {μ : X → ℝ} (C : Finset (I → X))
    (hC : ∀ (σ : Equiv.Perm I) t, t ∈ C → t ∘ σ ∈ C)
    (i j : I) (x : X) : fixedSuccess μ C i x = fixedSuccess μ C j x := by
  classical
  simpa using fixedSuccess_comp C hC (Equiv.swap i j) i x

/-- An injective restriction containing the prescribed position keeps that position fixed. -/
theorem sum_fixedWeight_mul_restrict_hit {k : ℕ} {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (e : Fin k ↪ I) (s : Fin k)
    (x : X) (g : (Fin k → X) → ℝ) :
    (∑ t, fixedWeight μ (e s) x t * g (t ∘ e)) =
      ∑ a, fixedWeight μ s x a * g a := by
  classical
  rw [sum_fixedWeight_mul_update hμ (e s) x,
    sum_fixedWeight_mul_update (I := Fin k) hμ s x]
  have he (t : I → X) : Function.update t (e s) x ∘ e =
      Function.update (t ∘ e) s x := by
    funext j
    by_cases hj : j = s
    · subst j
      simp
    · have hij : e j ≠ e s := fun h => hj (e.injective h)
      simp [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hij]
  simp_rw [he]
  simpa only [mul_comm] using Palette.sum_injective_restriction_weight hμ e e.injective
    (fun a => g (Function.update a s x))

/-- An injective restriction avoiding the fixed position is still independently sampled. -/
theorem sum_fixedWeight_mul_restrict_miss {k : ℕ} {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (e : Fin k ↪ I) (i : I)
    (hi : i ∉ Set.range e) (x : X) (g : (Fin k → X) → ℝ) :
    (∑ t, fixedWeight μ i x t * g (t ∘ e)) =
      ∑ a, (∏ s, μ (a s)) * g a := by
  classical
  rw [sum_fixedWeight_mul_update hμ]
  have he (t : I → X) : Function.update t i x ∘ e = t ∘ e := by
    funext s
    have hs : e s ≠ i := fun h => hi ⟨s, h⟩
    simp [Function.comp_apply, Function.update_of_ne hs]
  simp_rw [he]
  simpa only [mul_comm] using Palette.sum_injective_restriction_weight hμ e e.injective g

end SingletonTransfer.WeightedKernel
