module

public import SingletonTransfer.Reduced.BlockProductSampling
public import SingletonTransfer.Cherry.K5Averaging

/-! A weighted lower tail for a sampled three-part constituent, and
exact pair marginals for all forbidden-cherry tests. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.K5Sampling

open WeightedKernel Reduced.Sampling K5Averaging
open scoped BigOperators

universe u v
variable {J : Type u} {X : Type v} [Fintype J] [DecidableEq J] [Fintype X]
attribute [local instance] Classical.propDecidable

theorem block_lower_tail {ℓ : ℕ} (hℓ : 0 < ℓ)
    (e : Fin 3 ↪ J) (g : (Fin 3 → X) → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    event (piWeight (fun _ : J × Fin ℓ => μ))
      (fun ω => blockProductMean e g ω ≤ mean (piWeight (fun _ : Fin 3 => μ)) g-δ) ≤
        Real.exp (-2*δ^2*((ℓ : ℝ)/(9*((Fintype.card J : ℝ)+1)))) := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hbudget : (ℓ : ℝ)/(9*((Fintype.card J : ℝ)+1)) *
      ∑ _ : J × Fin ℓ, (3/(ℓ : ℝ))^2 ≤ 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,nsmul_eq_mul]
    have heq : (ℓ : ℝ)/(9*((Fintype.card J : ℝ)+1)) *
        (((Fintype.card J : ℝ)*ℓ)*(3/(ℓ : ℝ))^2) =
          (Fintype.card J : ℝ)/((Fintype.card J : ℝ)+1) := by
      field_simp
      ring
    rw [heq]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have htail := Probability.bounded_differences_lower_tail_weighted μ hμ
    (blockProductMean e g) (fun _ : J × Fin ℓ => 3/(ℓ : ℝ))
    (fun p ω v => blockProductMean_bounded_difference hℓ e g hg p ω v)
    δ ((ℓ : ℝ)/(9*((Fintype.card J : ℝ)+1))) hδ hbudget
  have hmean : (∑ ω : J × Fin ℓ → X, blockProductMean e g ω * ∏ p, μ (ω p)) =
      mean (piWeight (fun _ : Fin 3 => μ)) g := by
    simpa only [mean,piWeight,mul_comm] using blockProductMean_expectation hℓ e g hμ
  rw [hmean] at htail
  have hiff (ω : J × Fin ℓ → X) :
      blockProductMean e g ω-mean (piWeight (fun _ : Fin 3 => μ)) g ≤ -δ ↔
        blockProductMean e g ω ≤ mean (piWeight (fun _ : Fin 3 => μ)) g-δ := by
    constructor <;> intro h <;> linarith only [h]
  simp only [hiff] at htail
  simpa only [event,mean,piWeight,mul_ite,mul_one,mul_zero] using htail

theorem sampled_pair_event {ℓ : ℕ} (p q : J × Fin ℓ) (hpq : p ≠ q)
    (B : X → X → Prop) {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ) :
    event (piWeight (fun _ : J × Fin ℓ => μ)) (fun ω => B (ω p) (ω q)) =
      mean μ (fun x => event μ (B x)) := by
  let e : Fin 2 → J × Fin ℓ := ![p,q]
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e]
  have hm := mean_restrict_injective (fun _ : J × Fin ℓ => μ) (fun _ => hμ)
    e he (fun a : Fin 2 → X => if B (a 0) (a 1) then (1 : ℝ) else 0)
  change mean (piWeight (fun _ : J × Fin ℓ => μ))
    (fun ω => if B (ω p) (ω q) then 1 else 0) = _
  calc
    _ = mean (piWeight (fun _ : Fin 2 => μ))
        (fun a => if B (a 0) (a 1) then (1 : ℝ) else 0) := by
      convert hm using 1
      apply congrArg (mean (piWeight (fun _ : J × Fin ℓ => μ)))
      funext ω
      simp only [e,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
      split_ifs <;> simp_all only [ite_true,ite_false]
    _ = _ := by
      rw [mean_pi_fin_succ]
      apply congrArg (mean μ)
      funext x
      rw [mean_pi_fin_succ]
      apply congrArg (mean μ)
      funext y
      simp only [Fin.cons_zero]
      exact mean_const (isProbabilityWeight_pi (fun _ : Fin 0 => hμ)) _

end SingletonTransfer.Cherry.K5Sampling
