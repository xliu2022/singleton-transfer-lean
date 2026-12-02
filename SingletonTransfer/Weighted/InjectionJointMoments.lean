module

public import SingletonTransfer.Weighted.UniformInjectionProduct
public import SingletonTransfer.Weighted.InjectionChannelContraction
public import SingletonTransfer.Weighted.ChannelCorrelation
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Joint membership under coordinatewise sampling without replacement

The proof peels off one actual injection position, uses its proved channel
correlation bound, and repeats. The error is independent of the number of
product factors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

def point {s : ℕ} (a : ∀ i, Fin s ↪ X i) (j : Fin s) : ∀ i, X i := fun i => a i j

def jointValue {s : ℕ} (f : Fin s → (∀ i, X i) → ℝ) (a : ∀ i, Fin s ↪ X i) : ℝ :=
  ∏ j, f j (point a j)

def jointMean {s : ℕ} (f : Fin s → (∀ i, X i) → ℝ) : ℝ :=
  mean (piWeight (fun i => uniformWeight (Fin s ↪ X i))) (jointValue f)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem jointValue_nonneg {s : ℕ} {f : Fin s → (∀ i, X i) → ℝ}
    (hf : ∀ j x, 0 ≤ f j x) (a : ∀ i, Fin s ↪ X i) : 0 ≤ jointValue f a :=
  Finset.prod_nonneg fun j _ => hf j (point a j)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem jointValue_le_one {s : ℕ} {f : Fin s → (∀ i, X i) → ℝ}
    (hf0 : ∀ j x, 0 ≤ f j x) (hf1 : ∀ j x, f j x ≤ 1)
    (a : ∀ i, Fin s ↪ X i) : jointValue f a ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => hf0 j (point a j)) (fun j _ => hf1 j (point a j))

theorem jointMean_succ {m : ℕ} (hm : ∀ i, m < Fintype.card (X i))
    (f : Fin (m + 1) → (∀ i, X i) → ℝ) :
    jointMean f =
      mean (piWeight (fun i => uniformWeight (Fin m ↪ X i)))
        (fun a => WeightedChannel.apply (piWeight (fun i => uniformWeight (X i)))
          (WeightedChannel.piKernel (fun i => kernel (J := Fin m) (X := X i))) (f 0) a *
            jointValue (fun j => f j.succ) a) := by
  have he (a : ∀ i, Fin (m + 1) ↪ X i) : jointValue f a =
      f 0 (point a 0) * jointValue (fun j => f j.succ) (tailProduct a) := by
    simp only [jointValue, Fin.prod_univ_succ]
    rfl
  change mean (piWeight (fun i => uniformWeight (Fin (m + 1) ↪ X i)))
    (fun a => jointValue f a) = _
  simp_rw [he]
  exact mean_product_head_times_tail hm (f 0) (jointValue (fun j => f j.succ))

/-- The deliberately coarse error `sε` covers the empty injection as well.
The hypotheses on the individual channels are discharged by the explicit
order bounds in `InjectionChannelContraction`. -/
theorem jointMean_product_abs_le {s : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (horder : ∀ i, s ≤ Fintype.card (X i))
    (herr : ∀ j < s, ∀ i, error (Fin j) (X i) ≤ ε)
    (f : Fin s → (∀ i, X i) → ℝ)
    (hf0 : ∀ j x, 0 ≤ f j x) (hf1 : ∀ j x, f j x ≤ 1) :
    |jointMean f - ∏ j, mean (piWeight (fun i => uniformWeight (X i))) (f j)| ≤
      (s : ℝ) * ε := by
  induction s with
  | zero =>
    let instEmptyEmbedding (i : ι) : Nonempty (Fin 0 ↪ X i) :=
      ⟨Function.Embedding.ofIsEmpty⟩
    have hprob := isProbabilityWeight_pi (fun i =>
      isProbabilityWeight_uniformWeight (V := Fin 0 ↪ X i))
    have hvalue : jointValue f = fun _ => 1 := by funext a; simp [jointValue]
    have hzero : jointMean f = 1 := by
      change mean _ (jointValue f) = 1
      rw [hvalue, mean_const hprob]
    simp [hzero]
  | succ m ih =>
    have hm (i : ι) : m < Fintype.card (X i) := lt_of_lt_of_le (Nat.lt_succ_self m) (horder i)
    let instVertex (i : ι) : Nonempty (X i) :=
      Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hm i))
    let instAnchor (i : ι) : Nonempty (Fin m ↪ X i) :=
      Function.Embedding.nonempty_of_card_le (by simpa using (hm i).le)
    let μ := piWeight (fun i => uniformWeight (X i))
    let ν := piWeight (fun i => uniformWeight (Fin m ↪ X i))
    let g := jointValue (fun j : Fin m => f j.succ)
    have hμ : Palette.IsProbabilityWeight μ :=
      isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
    have hν : Palette.IsProbabilityWeight ν :=
      isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
    have hstat := WeightedChannel.Stationary.pi (fun i =>
      stationary (J := Fin m) (X := X i) (by simpa using hm i))
    have hbound := meanZeroBound_pi (A := fun _ : ι => Fin m)
      (fun i => by simpa using hm i) (herr m (Nat.lt_succ_self m))
    have hcorr := hbound.correlation_abs_le hμ hν hstat hε (f 0) g
      (hf0 0) (hf1 0) (jointValue_nonneg (fun j => hf0 j.succ))
      (jointValue_le_one (fun j => hf0 j.succ) (fun j => hf1 j.succ))
    have hcorr' : |jointMean f - mean μ (f 0) * jointMean (fun j : Fin m => f j.succ)| ≤ ε := by
      rw [jointMean_succ hm]
      exact hcorr
    have htail := ih (fun i => (hm i).le)
      (fun j hj => herr j (Nat.lt_trans hj (Nat.lt_succ_self m)))
      (fun j : Fin m => f j.succ) (fun j => hf0 j.succ) (fun j => hf1 j.succ)
    have hhead0 : 0 ≤ mean μ (f 0) := mean_nonneg hμ.1 (hf0 0)
    have hhead1 : mean μ (f 0) ≤ 1 :=
      (mean_mono hμ.1 (hf1 0)).trans_eq (mean_const hμ 1)
    have hscaled : |mean μ (f 0) *
        (jointMean (fun j : Fin m => f j.succ) - ∏ j : Fin m, mean μ (f j.succ))| ≤
          (m : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg hhead0]
      calc
        _ ≤ mean μ (f 0) * ((m : ℝ) * ε) := mul_le_mul_of_nonneg_left htail hhead0
        _ ≤ 1 * ((m : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hhead1 (mul_nonneg (Nat.cast_nonneg _) hε)
        _ = _ := one_mul _
    rw [Fin.prod_univ_succ]
    calc
      _ = |(jointMean f - mean μ (f 0) * jointMean (fun j : Fin m => f j.succ)) +
          mean μ (f 0) * (jointMean (fun j : Fin m => f j.succ) -
            ∏ j : Fin m, mean μ (f j.succ))| := by congr 1; ring
      _ ≤ |jointMean f - mean μ (f 0) * jointMean (fun j : Fin m => f j.succ)| +
          |mean μ (f 0) * (jointMean (fun j : Fin m => f j.succ) -
            ∏ j : Fin m, mean μ (f j.succ))| := abs_add_le _ _
      _ ≤ ε + (m : ℝ) * ε := add_le_add hcorr' hscaled
      _ = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring

end SingletonTransfer.InjectionChannel
