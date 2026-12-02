module

public import SingletonTransfer.Cherry.K5BlockSamplingTail
public import SingletonTransfer.Weighted.FiniteAvoidance
public import SingletonTransfer.Reduced.CoordinateSamplingBudget

/-! One actual sample simultaneously preserves every constituent and
avoids every prescribed rare cherry at every pair of sample positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.K5Sampling

open WeightedKernel Reduced.Sampling K5Averaging
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def sampleBudget (j t b ℓ : ℕ) (d τ : ℝ) : Prop :=
  (t : ℝ)*Real.exp (-2*(d/2)^2*((ℓ : ℝ)/(9*((j : ℝ)+1)))) +
    (b : ℝ)*(ℓ : ℝ)^2*τ < 1

theorem exists_sample_parameters (j t b : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ τ : ℝ, 0 < τ ∧ sampleBudget j t b ℓ d τ := by
  let a : ℝ := 2*(d/2)^2/(9*((j : ℝ)+1))
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨ℓ,hℓ,hℓtail⟩ := exists_length_mul_exp_le ha
    (by positivity : (0 : ℝ) < 1/(4*((t : ℝ)+1)))
  let τ : ℝ := 1/(4*((b : ℝ)+1)*(ℓ : ℝ)^2)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  refine ⟨ℓ,hℓ,τ,hτ,?_⟩
  have hℓone : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hE : Real.exp (-a*ℓ) ≤ 1/(4*((t : ℝ)+1)) := by
    exact (le_mul_of_one_le_left (Real.exp_nonneg _) hℓone).trans hℓtail
  have hfirst : (t : ℝ)*Real.exp (-a*ℓ) ≤ 1/4 := by
    calc
      _ ≤ ((t : ℝ)+1)*Real.exp (-a*ℓ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ ≤ ((t : ℝ)+1)*(1/(4*((t : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by field_simp
  have hsecond : (b : ℝ)*(ℓ : ℝ)^2*τ ≤ 1/4 := by
    have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    have he : (b : ℝ)*(ℓ : ℝ)^2*τ = (b : ℝ)/(4*((b : ℝ)+1)) := by
      dsimp only [τ]
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*((b : ℝ)+1))).mpr
    linarith
  have hexp : -a*(ℓ : ℝ) = -2*(d/2)^2*((ℓ : ℝ)/(9*((j : ℝ)+1))) := by
    dsimp only [a]
    ring
  rw [hexp] at hfirst
  unfold sampleBudget
  linarith only [hfirst,hsecond]

universe u v
variable {J T D : Type u} {X : Type v}
  [Fintype J] [DecidableEq J] [Fintype T] [Fintype D] [Fintype X]

theorem exists_good_block_sample {ℓ : ℕ} (hℓ : 0 < ℓ)
    {d τ : ℝ} (hd : 0 < d) {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (e : T → Fin 3 ↪ J) (g : T → (Fin 3 → X) → ℝ)
    (hg : ∀ t x, g t x ∈ Set.Icc (0 : ℝ) 1)
    (hden : ∀ t, d ≤ mean (piWeight (fun _ : Fin 3 => μ)) (g t))
    (p q : D → J) (hpq : ∀ b, p b ≠ q b) (bad : D → X → X → Prop)
    (hbad : ∀ b, mean μ (fun x => event μ (bad b x)) ≤ τ)
    (hbudget : sampleBudget (Fintype.card J) (Fintype.card T) (Fintype.card D) ℓ d τ) :
    ∃ ω : J × Fin ℓ → X,
      (∀ t, d/2 < blockProductMean (e t) (g t) ω) ∧
      ∀ b a a', ¬ bad b (ω (p b,a)) (ω (q b,a')) := by
  let ν := piWeight (fun _ : J × Fin ℓ => μ)
  have hν : Palette.IsProbabilityWeight ν := isProbabilityWeight_pi (fun _ => hμ)
  let fail (t : T) (ω : J × Fin ℓ → X) := blockProductMean (e t) (g t) ω ≤ d/2
  let hit (z : D × Fin ℓ × Fin ℓ) (ω : J × Fin ℓ → X) :=
    bad z.1 (ω (p z.1,z.2.1)) (ω (q z.1,z.2.2))
  have hfail (t : T) : event ν (fail t) ≤
      Real.exp (-2*(d/2)^2*((ℓ : ℝ)/(9*((Fintype.card J : ℝ)+1)))) := by
    apply le_trans ?_ (block_lower_tail hℓ (e t) (g t) (hg t) hμ (half_pos hd).le)
    apply event_mono hν.1
    intro ω hω
    dsimp only [fail] at hω
    linarith only [hω,hden t]
  have hhit (z : D × Fin ℓ × Fin ℓ) : event ν (hit z) ≤ τ := by
    have hne : (p z.1,z.2.1) ≠ (q z.1,z.2.2) :=
      fun h => hpq z.1 (congrArg Prod.fst h)
    exact (sampled_pair_event _ _ hne (bad z.1) hμ).trans_le (hbad z.1)
  obtain ⟨ω,hω,hhit⟩ := exists_avoid_two_families hν fail hit hfail hhit (by
    simpa only [sampleBudget,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two,mul_assoc]
      using hbudget)
  exact ⟨ω,fun t => lt_of_not_ge (hω t),fun b a a' => hhit (b,a,a')⟩

end SingletonTransfer.Cherry.K5Sampling
