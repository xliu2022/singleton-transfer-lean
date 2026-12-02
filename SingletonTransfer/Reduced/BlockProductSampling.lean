module

public import SingletonTransfer.Weighted.IndependentMarginals
public import SingletonTransfer.Weighted.EmpiricalSampling
public import SingletonTransfer.Probability.FiniteBoundedDifferences

/-! Independent labelled samples in finite classes. A constituent mean
has the exact original expectation and a uniform one-entry influence
bound, independent of the colour alphabet. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Reduced.Sampling

open WeightedKernel
open scoped BigOperators

universe u v
variable {J : Type u} {X : Type v} [Fintype J] [DecidableEq J] [Fintype X]
attribute [local instance] Classical.propDecidable

def blockProductMean {k ℓ : ℕ} (e : Fin k → J) (g : (Fin k → X) → ℝ)
    (ω : J × Fin ℓ → X) : ℝ :=
  mean (piWeight (fun _ : Fin k => uniformFinWeight ℓ))
    (fun a => g (fun i => ω (e i,a i)))

theorem blockProductMean_expectation {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (e : Fin k ↪ J) (g : (Fin k → X) → ℝ)
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ) :
    mean (piWeight (fun _ : J × Fin ℓ => μ)) (blockProductMean e g) =
      mean (piWeight (fun _ : Fin k => μ)) g := by
  unfold blockProductMean
  rw [mean_swap]
  have hmarg (a : Fin k → Fin ℓ) :
      mean (piWeight (fun _ : J × Fin ℓ => μ))
        (fun ω => g (fun i => ω (e i,a i))) =
          mean (piWeight (fun _ : Fin k => μ)) g := by
    exact mean_restrict_injective (fun _ : J × Fin ℓ => μ) (fun _ => hμ)
      (fun i => (e i,a i)) (fun i j h => e.injective (congrArg Prod.fst h)) g
  simp_rw [hmarg]
  exact mean_const (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformFinWeight hℓ)) _

omit [Fintype J] [Fintype X] in
theorem blockProductMean_bounded_difference {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (e : Fin k → J) (g : (Fin k → X) → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (p : J × Fin ℓ) (ω : J × Fin ℓ → X) (v : X) :
    |blockProductMean e g ω-blockProductMean e g (Function.update ω p v)| ≤
      (k : ℝ)/ℓ := by
  let ν := piWeight (fun _ : Fin k => uniformFinWeight ℓ)
  have hν : Palette.IsProbabilityWeight ν :=
    isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformFinWeight hℓ)
  let old (a : Fin k → Fin ℓ) := g (fun i => ω (e i,a i))
  let new (a : Fin k → Fin ℓ) := g (fun i => Function.update ω p v (e i,a i))
  let cost (a : Fin k → Fin ℓ) : ℝ := ∑ i, if a i = p.2 then 1 else 0
  have hpoint (a : Fin k → Fin ℓ) : |old a-new a| ≤ cost a := by
    by_cases hex : ∃ i, a i = p.2
    · obtain ⟨i,hi⟩ := hex
      have hcost : (1 : ℝ) ≤ cost a := by
        have h := Finset.single_le_sum
          (f := fun j : Fin k => if a j = p.2 then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        simpa only [hi,ite_true] using h
      apply le_trans ?_ hcost
      exact abs_le.mpr ⟨by linarith only [(hg (fun i => ω (e i,a i))).1,
        (hg (fun i => Function.update ω p v (e i,a i))).2],
        by linarith only [(hg (fun i => ω (e i,a i))).2,
          (hg (fun i => Function.update ω p v (e i,a i))).1]⟩
    · have hne (i : Fin k) : (e i,a i) ≠ p := by
        intro h
        exact hex ⟨i,congrArg Prod.snd h⟩
      have he : old a = new a := by
        apply congrArg g
        funext i
        exact (Function.update_of_ne (hne i) v ω).symm
      rw [he,sub_self,abs_zero]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  have hcost : mean ν cost = (k : ℝ)/ℓ := by
    rw [show cost = (fun a => ∑ i, if a i = p.2 then (1 : ℝ) else 0) from rfl,mean_sum]
    have hterm (i : Fin k) : mean ν (fun a => if a i = p.2 then (1 : ℝ) else 0) =
        1/(ℓ : ℝ) := by
      calc
        _ = mean (uniformFinWeight ℓ) (fun b => if b = p.2 then (1 : ℝ) else 0) :=
          mean_coordinate_lift (fun _ : Fin k => isProbabilityWeight_uniformFinWeight hℓ)
            i (fun b => if b = p.2 then (1 : ℝ) else 0)
        _ = _ := by simp [mean,uniformFinWeight]
    simp only [hterm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
  change |mean ν old-mean ν new| ≤ _
  rw [← mean_sub]
  calc
    _ ≤ ∑ a, |ν a*(old a-new a)| := Finset.abs_sum_le_sum_abs _ _
    _ = mean ν (fun a => |old a-new a|) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [abs_mul,abs_of_nonneg (hν.1 a)]
    _ ≤ mean ν cost := mean_mono hν.1 hpoint
    _ = _ := hcost

end SingletonTransfer.Reduced.Sampling
