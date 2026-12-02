module

public import SingletonTransfer.Regularity.ChangedSourceEnergy
public import SingletonTransfer.Regularity.HierarchyDecoding

/-!
# Energy under approximate refinement with an actual decoder

Exact refinement may fail after lower hierarchy labels are repaired. A real
map from new labels to old labels still supplies an approximately measurable
coarse conditional mean. Its variational energy gives one-sided energy
monotonicity, up to twice the actual decoding-error mass. Compatible local
hierarchy decoders therefore suffice without pretending they give exact
refinement or requiring any cell-volume floor.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators symmDiff
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w}
  [Fintype X] [Fintype A] [Fintype B]

omit [Fintype A] in
/-- Every function measurable in a finite partition gives a variational
lower bound for that partition's actual conditional-mean energy. -/
theorem partitionEnergy_variational_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (q : X → B) (f h : X → ℝ)
    (hh : h.FactorsThrough q) :
    2 * WeightedKernel.inner μ f h - normSq μ h ≤ partitionEnergy μ q f := by
  have hpair := conditionalAverage_pairing_of_factors hμ q f h hh
  have hsq : normSq μ (fun x => conditionalAverage μ q f x - h x) =
      partitionEnergy μ q f + normSq μ h - 2 * WeightedKernel.inner μ f h := by
    rw [← hpair]
    simp only [normSq, partitionEnergy, WeightedKernel.inner,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hn := normSq_nonneg hμ (fun x => conditionalAverage μ q f x - h x)
  linarith

/-- A supplied decoder yields approximate energy monotonicity. Its error is
the mass of actual points where the old label is not the decoded new label. -/
theorem partitionEnergy_le_of_approximate_refinement {μ f : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (p : X → A) (q : X → B) (decode : B → A) :
    partitionEnergy μ p f ≤ partitionEnergy μ q f +
      2 * mass μ (changedLabels p (decode ∘ q)) := by
  let h : X → ℝ := fun x => cellAverage μ p f (decode (q x))
  have hh : h.FactorsThrough q := by
    intro x y hxy
    dsimp only [h]
    rw [hxy]
  have hvar := partitionEnergy_variational_le hμ q f h hh
  have hself := conditionalAverage_pairing hμ p f (cellAverage μ p f)
  change WeightedKernel.inner μ (conditionalAverage μ p f)
      (conditionalAverage μ p f) = WeightedKernel.inner μ f (conditionalAverage μ p f) at hself
  rw [inner_self] at hself
  change partitionEnergy μ p f =
    WeightedKernel.inner μ f (conditionalAverage μ p f) at hself
  have hpoint (x : X) :
      2 * f x * conditionalAverage μ p f x - conditionalAverage μ p f x ^ 2 -
        (2 * f x * h x - h x ^ 2) ≤
          2 * indicator (changedLabels p (decode ∘ q)) x := by
    by_cases hx : p x = decode (q x)
    · have havg : conditionalAverage μ p f x = h x := by
        dsimp only [conditionalAverage, h]
        rw [hx]
      simp only [havg, sub_self]
      have hnot : x ∉ changedLabels p (decode ∘ q) := by
        simpa only [mem_changedLabels, Function.comp_apply, not_not] using hx
      simp only [indicator, hnot, ite_false, mul_zero, le_refl]
    · have hyes : x ∈ changedLabels p (decode ∘ q) := by
        simpa only [mem_changedLabels, Function.comp_apply] using hx
      simp only [indicator, hyes, ite_true, mul_one]
      have hc := conditionalAverage_mem_Icc hμ hf p x
      have hd : h x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨cellAverage_nonneg hμ (fun y => (hf y).1) p (decode (q x)),
          cellAverage_le_one hμ (fun y => (hf y).2) p (decode (q x))⟩
      have hab : |conditionalAverage μ p f x - h x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hc.1, hc.2, hd.1, hd.2]
      have hcoef : |2 * f x - conditionalAverage μ p f x - h x| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [hc.1, hc.2, hd.1, hd.2, (hf x).1, (hf x).2]
      calc
        _ = (conditionalAverage μ p f x - h x) *
            (2 * f x - conditionalAverage μ p f x - h x) := by ring
        _ ≤ |(conditionalAverage μ p f x - h x) *
            (2 * f x - conditionalAverage μ p f x - h x)| := le_abs_self _
        _ = |conditionalAverage μ p f x - h x| *
            |2 * f x - conditionalAverage μ p f x - h x| := abs_mul _ _
        _ ≤ 1 * 2 := mul_le_mul hab hcoef (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset X))
    (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hμ x))
  have heq : (∑ x, μ x *
      (2 * f x * conditionalAverage μ p f x - conditionalAverage μ p f x ^ 2 -
        (2 * f x * h x - h x ^ 2))) =
      2 * WeightedKernel.inner μ f (conditionalAverage μ p f) - partitionEnergy μ p f -
        (2 * WeightedKernel.inner μ f h - normSq μ h) := by
    simp only [WeightedKernel.inner, partitionEnergy, normSq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hmass : (∑ x, μ x * (2 * indicator (changedLabels p (decode ∘ q)) x)) =
      2 * mass μ (changedLabels p (decode ∘ q)) := by
    rw [← mean_indicator]
    simp only [mean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [heq, hmass, ← hself] at hsum
  linarith only [hsum, hvar]

/-- Uniform weights turn the decoding loss into the actual changed-point
fraction. Empty assignment spaces remain valid under totalized division. -/
theorem partitionEnergy_uniform_le_of_approximate_refinement
    {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (p : X → A) (q : X → B) (decode : B → A) :
    partitionEnergy (uniformWeight X) p f ≤ partitionEnergy (uniformWeight X) q f +
      2 * (((changedLabels p (decode ∘ q)).card : ℝ) / Fintype.card X) := by
  have h := partitionEnergy_le_of_approximate_refinement (μ := uniformWeight X)
    (fun x => by dsimp only [uniformWeight]; positivity) hf p q decode
  simpa only [mass_uniform] using h

end SingletonTransfer.Regularity
