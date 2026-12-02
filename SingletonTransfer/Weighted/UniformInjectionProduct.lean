module

public import SingletonTransfer.Weighted.UniformInjectionExtension
public import SingletonTransfer.Weighted.RectangularPiKernel

/-! # Actual coordinatewise injection laws and their punctured product sections -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

def piSigmaEquiv {ι : Type u} (A : ι → Type v) (B : ∀ i, A i → Type w) :
    (∀ i, Σ a : A i, B i a) ≃ (Σ a : ∀ i, A i, ∀ i, B i (a i)) where
  toFun p := ⟨fun i => (p i).1, fun i => (p i).2⟩
  invFun p := fun i => ⟨p.1 i, p.2 i⟩
  left_inv p := by funext i; rfl
  right_inv p := by cases p; rfl

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {m : ℕ}

def productSplitEquiv : (∀ i, Fin (m + 1) ↪ X i) ≃
    (Σ a : ∀ i, Fin m ↪ X i, ∀ i, remaining (a i)) :=
  (Equiv.piCongrRight fun _ => splitEquiv).trans
    (piSigmaEquiv (fun i => Fin m ↪ X i) (fun _ a => remaining a))

def consProduct (a : ∀ i, Fin m ↪ X i) (x : ∀ i, remaining (a i)) :
    ∀ i, Fin (m + 1) ↪ X i := fun i => consEmbedding (a i) (x i)

def tailProduct (a : ∀ i, Fin (m + 1) ↪ X i) : ∀ i, Fin m ↪ X i :=
  (productSplitEquiv a).1

omit [Fintype ι] [DecidableEq ι] in
theorem consProduct_zero (a : ∀ i, Fin m ↪ X i) (x : ∀ i, remaining (a i)) :
    (fun i => consProduct a x i 0) = fun i => (x i).val := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem consProduct_succ (a : ∀ i, Fin m ↪ X i) (x : ∀ i, remaining (a i))
    (j : Fin m) : (fun i => consProduct a x i j.succ) = fun i => a i j := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem tailProduct_consProduct (a : ∀ i, Fin m ↪ X i)
    (x : ∀ i, remaining (a i)) : tailProduct (consProduct a x) = a := by
  have h := productSplitEquiv.apply_symm_apply (⟨a, x⟩ :
    Σ a : ∀ i, Fin m ↪ X i, ∀ i, remaining (a i))
  exact congrArg Sigma.fst h

theorem mean_product_injection_succ (f : (∀ i, Fin (m + 1) ↪ X i) → ℝ) :
    mean (piWeight (fun i => uniformWeight (Fin (m + 1) ↪ X i))) f =
      mean (piWeight (fun i => uniformWeight (Fin m ↪ X i)))
        (fun a => mean (piWeight (fun i => uniformWeight (remaining (a i))))
          (fun x => f (consProduct a x))) := by
  simp only [pi_uniformWeight]
  have hc (a : ∀ i, Fin m ↪ X i) :
      Fintype.card (∀ i, remaining (a i)) = ∏ i, (Fintype.card (X i) - m) := by
    simp only [Fintype.card_pi, Fintype.card_coe, card_remaining, Fintype.card_fin]
  calc
    _ = mean (uniformWeight (Σ a : ∀ i, Fin m ↪ X i, ∀ i, remaining (a i)))
        (fun p => f (productSplitEquiv.symm p)) :=
      (mean_uniform_equiv productSplitEquiv.symm f).symm
    _ = _ := mean_uniform_sigma_of_card hc _

section RowWeights

variable {J : Type w} [Fintype J]

omit [Fintype ι] [DecidableEq ι] in
theorem rowWeight_eq_pushWeight (i : ι) (hm : Fintype.card J < Fintype.card (X i))
    (a : J ↪ X i) :
    (fun x => uniformWeight (X i) x * kernel a x) =
      Palette.pushWeight (Subtype.val : remaining a → X i) (uniformWeight (remaining a)) := by
  classical
  funext x
  let f : X i → ℝ := fun z => if z = x then 1 else 0
  have h := (apply_eq_outsideMean hm f a).trans (outsideMean_eq_mean_remaining hm f a)
  have h' : uniformWeight (X i) x * kernel a x =
      mean (uniformWeight (remaining a)) (fun z => if z.val = x then 1 else 0) := by
    simpa [WeightedChannel.apply, f] using h
  apply h'.trans
  simp only [mean, Palette.pushWeight, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.val = x <;> simp [hz]

end RowWeights

theorem apply_pi_eq_punctured_mean (hm : ∀ i, m < Fintype.card (X i))
    (f : (∀ i, X i) → ℝ) (a : ∀ i, Fin m ↪ X i) :
    WeightedChannel.apply (piWeight (fun i => uniformWeight (X i)))
        (WeightedChannel.piKernel (fun i => kernel (J := Fin m) (X := X i))) f a =
      mean (piWeight (fun i => uniformWeight (remaining (a i))))
        (fun x => f (fun i => (x i).val)) := by
  have he : (fun i x => uniformWeight (X i) x * kernel (a i) x) =
      fun i => Palette.pushWeight (Subtype.val : remaining (a i) → X i)
        (uniformWeight (remaining (a i))) := by
    funext i
    exact rowWeight_eq_pushWeight i (by simpa using hm i) (a i)
  calc
    _ = mean (piWeight (fun i x => uniformWeight (X i) x * kernel (a i) x)) f := by
      simp only [WeightedChannel.apply, WeightedChannel.piKernel, piWeight, mean,
        Finset.prod_mul_distrib]
    _ = _ := by
      rw [he, ← pushWeight_pi_map, mean_pushWeight]
      rfl

theorem mean_product_head_times_tail (hm : ∀ i, m < Fintype.card (X i))
    (f : (∀ i, X i) → ℝ) (g : (∀ i, Fin m ↪ X i) → ℝ) :
    mean (piWeight (fun i => uniformWeight (Fin (m + 1) ↪ X i)))
      (fun a => f (fun i => a i 0) * g (tailProduct a)) =
      mean (piWeight (fun i => uniformWeight (Fin m ↪ X i)))
        (fun a => WeightedChannel.apply (piWeight (fun i => uniformWeight (X i)))
          (WeightedChannel.piKernel (fun i => kernel (J := Fin m) (X := X i))) f a * g a) := by
  rw [mean_product_injection_succ]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp only [consProduct_zero, tailProduct_consProduct]
  rw [mean_mul_const, apply_pi_eq_punctured_mean hm]

end SingletonTransfer.InjectionChannel
