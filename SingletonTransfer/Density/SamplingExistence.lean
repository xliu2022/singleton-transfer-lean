module

public import SingletonTransfer.Density.SamplingPair
public import SingletonTransfer.Density.SamplingConditional
public import SingletonTransfer.Density.SamplingUnion

/-! An injective finite sample preserving all prescribed pair neighborhoods. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The finite neighborhood sampling lemma used in the codegree limit proof. -/
theorem exists_injective_sample (A : V → V → Finset V) (m : ℕ) {a ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he0 : 0 < ε) (he1 : ε ≤ 1)
    (hm : 4 / ε ≤ (m : ℝ))
    (hprob : (m : ℝ)^2 * (Real.exp (-ε^2 * (m : ℝ) / 2) +
      1 / (Fintype.card V : ℝ)) < 1)
    (hA : ∀ u v, u ≠ v → a * Fintype.card V ≤ (A u v).card) :
    ∃ f : Fin m ↪ V, ∀ i j, i ≠ j →
      (a-ε) * (m : ℝ) ≤
        ((Finset.univ.filter (fun k => f k ∈ A (f i) (f j))).card : ℝ) := by
  classical
  apply exists_injective_sample_of_pair_bounds A m hprob
  · intro i j hij
    exact (finiteProb_collision (V := V) hij).le
  · intro i j hij
    exact finiteProb_deficient_pair A i j hij ha0 ha1 he0 he1 hm hA

end SingletonTransfer.SamplingProbability
