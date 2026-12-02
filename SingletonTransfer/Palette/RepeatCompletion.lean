module

public import SingletonTransfer.Palette.CompletionDegree
public import SingletonTransfer.Palette.HomDensityWeights
public import SingletonTransfer.Weighted.EmpiricalSampling
public import SingletonTransfer.Weighted.IndependentMarginals

/-! Filling only repeated tuples makes all palette inputs legal without creating injective rainbow copies. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {I : Type u} {V : Type v} [Fintype I] [Fintype V]

def repeatCompletion (P : Palette k V) : Palette k V where
  tuples := Finset.univ.filter fun x => ¬ Function.Injective x ∨ x ∈ P.tuples

@[simp] theorem mem_repeatCompletion (P : Palette k V) (x : Fin k → V) :
    x ∈ P.repeatCompletion.tuples ↔ ¬ Function.Injective x ∨ x ∈ P.tuples := by
  simp only [repeatCompletion,Finset.mem_filter,Finset.mem_univ,true_and]

omit [Fintype I] in
theorem tuples_subset_repeatCompletion (P : Palette k V) : P.tuples ⊆ P.repeatCompletion.tuples :=
  fun x hx => (mem_repeatCompletion P x).mpr (Or.inr hx)

omit [Fintype I] [Fintype V] in
theorem HasMinCodegree.repeatCompletion {n : ℕ} {P : Palette k (Fin n)} {d : ℝ}
    (hP : P.HasMinCodegree (d*n)) (hn : 0 < n) (hd1 : d ≤ 1) :
    P.repeatCompletion.CompletionDegreeAtLeast (uniformFinWeight n) d := by
  intro f x
  have hmass (S : Finset (Fin n)) : mass (uniformFinWeight n) S = (S.card : ℝ)/n := by
    simp only [mass,uniformFinWeight,Finset.sum_const,nsmul_eq_mul,mul_one_div]
  by_cases hx : Function.Injective x
  · have hsub : P.completionSet f x ⊆ P.repeatCompletion.completionSet f x := by
      intro v hv
      exact (mem_completionSet _ _ _ _).mpr
        (P.tuples_subset_repeatCompletion ((mem_completionSet _ _ _ _).mp hv))
    rw [hmass]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    exact (hP f x hx).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  · have hfull : P.repeatCompletion.completionSet f x = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      apply (mem_completionSet _ _ _ _).mpr
      apply (mem_repeatCompletion P _).mpr
      apply Or.inl
      intro hfull
      apply hx
      intro i j hij
      apply Subtype.ext
      apply hfull
      simpa only [completeTuple_other] using hij
    rw [hfull]
    simpa only [mass] using hd1.trans_eq (isProbabilityWeight_uniformFinWeight hn).2.symm

omit [Fintype V] in
theorem homDensity_repeatCompletion_le_of_free (A : Palette k I) (hA : A.Rainbow)
    {n : ℕ} (P : Palette k (Fin n)) (hfree : ¬ Nonempty (Embedding A P)) (hn : 0 < n) :
    homDensity A P.repeatCompletion (uniformFinWeight n) ≤ (Fintype.card I : ℝ)^2/n := by
  let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hpoint (f : I → Fin n) : indicator (homFunctions A P.repeatCompletion) f ≤
      if Function.Injective f then (0 : ℝ) else 1 := by
    by_cases hf : f ∈ homFunctions A P.repeatCompletion
    · have hninj : ¬ Function.Injective f := by
        intro hinj
        apply hfree
        refine ⟨⟨f,hinj,?_⟩⟩
        intro t ht
        have h := (mem_repeatCompletion P _).mp (mem_homFunctions.mp hf t ht)
        exact h.resolve_left (fun hbad => hbad (hinj.comp (hA t ht)))
      simp only [indicator,ite_eq_left hf,ite_eq_right hninj,le_refl]
    · rw [indicator,ite_eq_right hf]
      split_ifs <;> norm_num
  rw [homDensity_eq_mean]
  have hμ := isProbabilityWeight_uniformFinWeight hn
  have htail := mean_noninjective_unequal_le (fun _ : I => uniformFinWeight n) (fun _ => hμ)
    (B := 1/(n : ℝ)) (by positivity) (fun _ _ => le_rfl)
  exact (mean_mono (isProbabilityWeight_pi (fun _ : I => hμ)).1 hpoint).trans
    (by simpa only [mul_one_div] using htail)

end SingletonTransfer.Palette
