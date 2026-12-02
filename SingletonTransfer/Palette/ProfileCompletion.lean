module

public import SingletonTransfer.Regularity.EvaluatedCompletion
public import SingletonTransfer.Weighted.ProfileTrimming
public import SingletonTransfer.Palette.Induced
public import SingletonTransfer.Weighted.FiniteMeanInstances

/-!
# The retained profile palette and its completion degree

The profile in coordinate `i` contributes its `i`-th observed letter.
Closeness of the actual evaluation marginals guarantees a preimage for
every retained input, and normalizing the retained set loses at most its
deleted probability mass.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel TestSystem Regularity

universe u v
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A]

def profilePalette (R : Palette k A) : Palette k (Fin k → A) where
  tuples := Finset.univ.filter fun θ => (fun i => θ i i) ∈ R.tuples

@[simp] theorem mem_profilePalette (R : Palette k A) (θ : Fin k → Fin k → A) :
    θ ∈ (profilePalette R).tuples ↔ (fun i => θ i i) ∈ R.tuples := by
  simp only [profilePalette, Finset.mem_filter, Finset.mem_univ, true_and]

theorem profilePalette_completion_indicator (R : Palette k A)
    (S : Finset (Fin k → A)) (f : Fin k) (x : OtherPositions f → S) (θ : S) :
    indicator ((profilePalette R).induce S |>.completionSet f x) θ =
      indicator R.tuples (completeTuple f (fun j => (x j).val j.val) (θ.val f)) := by
  have he : (fun i => (Subtype.val ∘ completeTuple f x θ) i i) =
      completeTuple f (fun j => (x j).val j.val) (θ.val f) := by
    funext i
    by_cases hi : i = f
    · subst i
      simp only [Function.comp_apply, completeTuple_free]
    · simp only [Function.comp_apply, completeTuple, hi, dite_false]
  simp only [indicator, mem_completionSet, mem_induce, mem_profilePalette, he]
  split_ifs <;> rfl

variable {X : Fin k → Type v} [∀ i, Fintype (X i)]

theorem retained_profilePalette_completion
    (R : Palette k A) (e : ∀ i, X i → A)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    {d : ℝ}
    (hdegree : TensorCompletionAtLeast μ
      (fun x => indicator R.tuples (fun i => e i (x i))) d)
    {p : (Fin k → A) → ℝ} (hp : IsProbabilityWeight p)
    {η ζ : ℝ} (hηζ : η < ζ)
    (hclose : ∀ i, lawDistance (pushWeight (e i) (μ i)) (profileMarginal p i) ≤ η)
    (hretained : 0 < mass p (retainedProfiles p ζ)) :
    ((profilePalette R).induce (retainedProfiles p ζ)).CompletionDegreeAtLeast
      (normalizedRestriction p (retainedProfiles p ζ))
        (d - η - mass p (retainedProfiles p ζ)ᶜ) := by
  intro f x
  let a : OtherPositions f → A := fun j => (x j).val j.val
  have ha (j : OtherPositions f) : 0 < pushWeight (e j.val) (μ j.val) (a j) := by
    have hpj : ζ ≤ profileMarginal p j.val (a j) :=
      (mem_retainedProfiles p ζ (x j).val).mp (x j).property j.val
    have hdist : |pushWeight (e j.val) (μ j.val) (a j) -
        profileMarginal p j.val (a j)| ≤ η :=
      (Finset.single_le_sum
        (fun b _ => abs_nonneg
          (pushWeight (e j.val) (μ j.val) b - profileMarginal p j.val b))
        (Finset.mem_univ (a j))).trans (hclose j.val)
    linarith only [(abs_le.mp hdist).1, hpj, hηζ]
  let g : A → ℝ := fun b => indicator R.tuples (completeTuple f a b)
  have hg (b : A) : g b ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [g, indicator]
    split_ifs <;> norm_num
  have hactual : d ≤ mean (pushWeight (e f) (μ f)) g :=
    evaluated_completion_ge R e hμ hdegree f a ha
  have hdist := (abs_mean_sub_le_lawDistance
    (pushWeight (e f) (μ f)) (profileMarginal p f) g
      (fun b => by rw [abs_of_nonneg (hg b).1]; exact (hg b).2)).trans (hclose f)
  have href : d - η ≤ mean p (fun θ => g (θ f)) := by
    have he : mean (profileMarginal p f) g = mean p (fun θ => g (θ f)) := by
      let : DecidableEq (Fin k) := Classical.decEq _
      exact (mean_pushWeight (fun θ : Fin k → A => θ f) p g).trans
        (mean_instances _ _ p (fun θ => g (θ f)))
    rw [he] at hdist
    linarith only [hactual, (abs_le.mp hdist).2]
  have hnorm := mean_normalizedRestriction_ge_sub hp (retainedProfiles p ζ) hretained
    (fun θ => g (θ f)) (fun θ => hg (θ f))
  have hnorm' : mean p (fun θ => g (θ f)) - mass p (retainedProfiles p ζ)ᶜ ≤
      mean (normalizedRestriction p (retainedProfiles p ζ)) (fun θ => g (θ.val f)) := by
    convert hnorm using 1
    congr 1
    apply congrArg (mass p)
    ext θ
    simp only [Finset.mem_compl]
  have he : mass (normalizedRestriction p (retainedProfiles p ζ))
      (((profilePalette R).induce (retainedProfiles p ζ)).completionSet f x) =
        mean (normalizedRestriction p (retainedProfiles p ζ)) (fun θ => g (θ.val f)) := by
    rw [← mean_indicator]
    apply congrArg (mean (normalizedRestriction p (retainedProfiles p ζ)))
    funext θ
    exact profilePalette_completion_indicator R (retainedProfiles p ζ) f x θ
  rw [he]
  exact (sub_le_sub_right href _).trans hnorm'

end SingletonTransfer.Palette
