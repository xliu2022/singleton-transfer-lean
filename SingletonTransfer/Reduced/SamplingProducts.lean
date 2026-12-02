module

public import SingletonTransfer.Reduced.SamplingBounds
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Product densities under sampling and concatenation

All coordinate classes may have different finite types. Their densities are
actual product-weighted averages; empirical weights count repeated sampled
vertices through the pushforward of uniform labelled positions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe u v w z

section Averages

variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

theorem average_equiv (e : A ≃ B) (f : B → ℝ) :
    average (fun a => f (e a)) = average f := by
  unfold average
  rw [e.sum_comp, Fintype.card_congr e]

theorem average_prod (f : A × B → ℝ) :
    average f = average (fun a => average (fun b => f (a, b))) := by
  simp only [average, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, div_div]
  congr 1
  ring

end Averages

section Products

variable {ι : Type u} {X : ι → Type v}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

/-- The product of uniform coordinate weights is uniform on the whole
dependent product. -/
theorem pi_uniformWeight :
    piWeight (fun i => uniformWeight (X i)) = uniformWeight (∀ i, X i) := by
  funext x
  simp only [piWeight, uniformWeight, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_div_distrib, Finset.prod_const_one]

theorem mean_pi_uniform_eq_average (f : (∀ i, X i) → ℝ) :
    mean (piWeight (fun i => uniformWeight (X i))) f = average f := by
  rw [pi_uniformWeight, average_eq_mean]

/-- The uniform product mean of a relation's indicator is exactly its density. -/
theorem mean_pi_uniform_indicator (D : Finset (∀ i, X i)) :
    mean (piWeight (fun i => uniformWeight (X i))) (indicator D) =
      (D.card : ℝ) / ∏ i, (Fintype.card (X i) : ℝ) := by
  rw [pi_uniformWeight, mean_indicator]
  simp only [mass, uniformWeight, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_pi, Nat.cast_prod, mul_one_div]

/-- Conditioning on one coordinate preserves the interval `[0,1]`. -/
theorem coordinateMean_mem_Icc {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {f : (∀ i, X i) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) (a : X i) : coordinateMean μ f i a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨coordinateMean_nonneg (fun j => (hμ j).1) (fun x => (hf x).1) i a,
    coordinateMean_le hμ (fun x => (hf x).2) i a⟩

/-- Replacing one coordinate distribution averages the old conditional
density against its new distribution. -/
theorem mean_pi_update {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i : ι) (ν : X i → ℝ) :
    mean (piWeight (Function.update μ i ν)) f = mean ν (coordinateMean μ f i) := by
  rw [mean_pi_split _ _ i]
  have hrest :
      (fun j : {j // j ≠ i} => Function.update μ i ν j) =
        fun j : {j // j ≠ i} => μ j := by
    funext j
    exact Function.update_of_ne j.property ν μ
  rw [Function.update_self, hrest]
  simp_rw [← coordinateMean_eq_split hμ f i]

/-- A sampled replacement of one class gives the average of the conditional
density along its labelled sample. -/
theorem mean_pi_update_empirical {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i : ι) {t : ℕ} (σ : Fin t → X i) :
    mean (piWeight (Function.update μ i
      (Palette.pushWeight σ (uniformWeight (Fin t))))) f =
        average (coordinateMean μ f i ∘ σ) := by
  rw [mean_pi_update hμ, mean_pushWeight, average_eq_mean]

omit [Fintype ι] [DecidableEq ι] in
/-- Uniform samples always give probability weights when their length is
positive. -/
theorem isProbabilityWeight_empiricalUniform (i : ι) {t : ℕ} (ht : 0 < t)
    (σ : Fin t → X i) :
    Palette.IsProbabilityWeight (Palette.pushWeight σ (uniformWeight (Fin t))) := by
  let : NeZero t := ⟨Nat.ne_of_gt ht⟩
  exact isProbabilityWeight_uniformWeight.pushWeight σ

variable {Y : ι → Type w} [∀ i, Fintype (Y i)]

omit [∀ i, Fintype (X i)] in
/-- Independent coordinate maps push forward their product weight to the
product of their pushforward weights. -/
theorem pushWeight_pi_map (σ : ∀ i, Y i → X i) (ν : ∀ i, Y i → ℝ) :
    Palette.pushWeight (fun y i => σ i (y i)) (piWeight ν) =
      piWeight (fun i => Palette.pushWeight (σ i) (ν i)) := by
  funext x
  simp only [Palette.pushWeight, Finset.sum_filter, piWeight]
  calc
    (∑ y : ∀ i, Y i, if (fun i => σ i (y i)) = x then ∏ i, ν i (y i) else 0) =
        ∑ y : ∀ i, Y i, ∏ i, if σ i (y i) = x i then ν i (y i) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [Fintype.prod_ite_zero, funext_iff]
    _ = ∏ i, ∑ a : Y i, if σ i a = x i then ν i a else 0 :=
      (Fintype.prod_sum (fun i a => if σ i a = x i then ν i a else 0)).symm

/-- Product empirical densities are means over the actual labelled sample
tuples, including their multiplicities. -/
theorem mean_pi_push_uniform (σ : ∀ i, Y i → X i) (f : (∀ i, X i) → ℝ) :
    mean (piWeight (fun i => Palette.pushWeight (σ i) (uniformWeight (Y i)))) f =
      average (fun y : ∀ i, Y i => f (fun i => σ i (y i))) := by
  rw [← pushWeight_pi_map, mean_pushWeight, pi_uniformWeight, average_eq_mean]
  rfl

variable {Z : ι → Type z} [∀ i, Fintype (Z i)]

/-- Split a uniformly chosen tuple of pairs into two independent uniformly
chosen tuples. -/
theorem average_pi_prod (f : (∀ i, Y i × Z i) → ℝ) :
    average f = average (fun y : ∀ i, Y i =>
      average (fun z : ∀ i, Z i => f (fun i => (y i, z i)))) := by
  have h := average_equiv (Equiv.arrowProdEquivProdArrow ι Y Z).symm f
  rw [average_prod] at h
  exact h.symm

end Products

section Concatenation

variable {V : Type v} {r t : ℕ}

/-- The labelled concatenation of all rounds, in round-major order. -/
def concatenate (σ : Fin r → Fin t → V) : Fin (r * t) → V :=
  fun a => σ (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

theorem concatenate_prod (σ : Fin r → Fin t → V) (a : Fin r × Fin t) :
    concatenate σ (finProdFinEquiv a) = σ a.1 a.2 := by
  simp only [concatenate, Equiv.symm_apply_apply]

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)]

omit [∀ i, Fintype (X i)] in
/-- Concatenation decomposes exactly into a uniformly chosen round map and,
within those rounds, a uniformly chosen position map. -/
theorem average_concatenate (σ : ∀ i, Fin r → Fin t → X i)
    (f : (∀ i, X i) → ℝ) :
    average (fun a : ι → Fin (r * t) => f (fun i => concatenate (σ i) (a i))) =
      average (fun w : ι → Fin r =>
        average (fun a : ι → Fin t => f (fun i => σ i (w i) (a i)))) := by
  have h := average_equiv
    (Equiv.piCongrRight (fun _ : ι => finProdFinEquiv (m := r) (n := t)))
    (fun a : ι → Fin (r * t) => f (fun i => concatenate (σ i) (a i)))
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, concatenate_prod] at h
  rw [← h, average_pi_prod]

/-- The empirical product density of all concatenated samples has the same
round-position decomposition. -/
theorem mean_concatenated_samples (σ : ∀ i, Fin r → Fin t → X i)
    (f : (∀ i, X i) → ℝ) :
    mean (piWeight (fun i => Palette.pushWeight (concatenate (σ i))
      (uniformWeight (Fin (r * t))))) f =
      average (fun w : ι → Fin r =>
        average (fun a : ι → Fin t => f (fun i => σ i (w i) (a i)))) := by
  rw [mean_pi_push_uniform, average_concatenate]

end Concatenation

section DensityConclusion

variable {k r t : ℕ} {X : Fin k → Type v} [∀ i, Fintype (X i)]

omit [∀ i, Fintype (X i)] in
/-- Good mixed-round densities give the desired density on all labelled
concatenated samples. -/
theorem average_concatenate_ge (hr : 0 < r)
    (σ : ∀ i, Fin r → Fin t → X i) (f : (∀ i, X i) → ℝ)
    {d ε : ℝ} (hd : d ≤ 1) (hε : 0 ≤ ε)
    (hcollision : (k.choose 2 : ℝ) / r ≤ ε / 2)
    (hf : ∀ x, 0 ≤ f x)
    (hinj : ∀ w : Fin k → Fin r, Function.Injective w →
      d - ε / 2 ≤ average (fun a : Fin k → Fin t => f (fun i => σ i (w i) (a i)))) :
    d - ε ≤ average (fun a : Fin k → Fin (r * t) =>
      f (fun i => concatenate (σ i) (a i))) := by
  rw [average_concatenate]
  exact average_round_density_ge hr _ hd hε hcollision
    (fun _ => average_nonneg fun _ => hf _) hinj

/-- The final density conclusion in the product-weight notation used for
all intermediate round profiles. -/
theorem mean_concatenated_samples_ge (hr : 0 < r)
    (σ : ∀ i, Fin r → Fin t → X i) (f : (∀ i, X i) → ℝ)
    {d ε : ℝ} (hd : d ≤ 1) (hε : 0 ≤ ε)
    (hcollision : (k.choose 2 : ℝ) / r ≤ ε / 2)
    (hf : ∀ x, 0 ≤ f x)
    (hinj : ∀ w : Fin k → Fin r, Function.Injective w →
      d - ε / 2 ≤ mean (piWeight (fun i =>
        Palette.pushWeight (σ i (w i)) (uniformWeight (Fin t)))) f) :
    d - ε ≤ mean (piWeight (fun i => Palette.pushWeight (concatenate (σ i))
      (uniformWeight (Fin (r * t))))) f := by
  rw [mean_pi_push_uniform]
  apply average_concatenate_ge hr σ f hd hε hcollision hf
  intro w hw
  simpa only [mean_pi_push_uniform] using hinj w hw

end DensityConclusion

end SingletonTransfer.Reduced.Sampling
