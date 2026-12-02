module

public import SingletonTransfer.Weighted.PrescribedRetainedPositions
public import SingletonTransfer.Weighted.PrescribedMarginalDistance
public import SingletonTransfer.Weighted.PrescribedInjectionChannel
public import SingletonTransfer.Weighted.ChannelSourceEmbedding

/-!
# The actual channel from one prescribed-injection position to any retained list

Fixed observations use the constant channel; free observations use the
proved injection channel on unused values, embedded back into the original
vertex type. This retains the actual zero-mass pinned values correctly.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open WeightedKernel Reduced.Sampling WeightedChannel

universe u v

attribute [local instance] Classical.propDecidable

variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P}

def freeValEmbedding (a : S ↪ X) : FreeVal a ↪ X := ⟨Subtype.val, Subtype.val_injective⟩

def retainedKernel (a : S ↪ X) (p : P) (R : Finset P) :
    (Fin (retainedCount S R) ↪ FreeVal a) → X → ℝ :=
  if p ∈ S then fun _ _ => 1
  else sourceEmbeddingKernel (freeValEmbedding a) InjectionChannel.kernel

theorem retained_probability (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (R : Finset P) :
    Palette.IsProbabilityWeight (uniformWeight (Fin (retainedCount S R) ↪ FreeVal a)) := by
  let : Nonempty (Fin (retainedCount S R) ↪ FreeVal a) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using retained_room a hPX R)
  exact isProbabilityWeight_uniformWeight

theorem retainedKernel_joint (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (p : P) (R : Finset P) (hpR : p ∉ R)
    (f : X → ℝ) (g : (Fin (retainedCount S R) ↪ FreeVal a) → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => f (e.val p) * g (retained a R e)) =
      mean (uniformWeight (Fin (retainedCount S R) ↪ FreeVal a))
        (fun b => apply (marginal a p) (retainedKernel a p R) f b * g b) := by
  by_cases hp : p ∈ S
  · rw [retainedKernel, ite_eq_left hp, marginal_fixed a hPX ⟨p, hp⟩]
    have happ (b : Fin (retainedCount S R) ↪ FreeVal a) :
        apply (pointWeight (a ⟨p, hp⟩)) (fun _ _ => 1) f b = f (a ⟨p, hp⟩) := by
      simpa only [WeightedChannel.apply, mul_one, mean] using mean_pointWeight (a ⟨p, hp⟩) f
    simp_rw [happ]
    rw [mean_const_mul]
    exact mean_fixed_times_retained_tail a hPX ⟨p, hp⟩ (retainedEmbedding S R) f g
  · rw [retainedKernel, ite_eq_right hp, marginal_free a hPX ⟨p, hp⟩]
    have hm : Fintype.card (Fin (retainedCount S R)) < Fintype.card (FreeVal a) := by
      simpa only [Fintype.card_fin] using retained_head_room a hPX ⟨p, hp⟩ R hpR
    have happ (b : Fin (retainedCount S R) ↪ FreeVal a) :
        apply (Palette.pushWeight (Subtype.val : FreeVal a → X) (uniformWeight (FreeVal a)))
          (sourceEmbeddingKernel (freeValEmbedding a) InjectionChannel.kernel) f b =
        InjectionChannel.outsideMean (fun x : FreeVal a => f x.val) b :=
      (apply_sourceEmbeddingKernel (freeValEmbedding a) (uniformWeight (FreeVal a))
        InjectionChannel.kernel f b).trans (InjectionChannel.apply_eq_outsideMean hm _ b)
    simp_rw [happ]
    exact mean_free_times_retained_tail a hPX ⟨p, hp⟩ (retainedEmbedding S R)
      (retainedEmbedding_ne R hpR) (fun x => f x.val) g

theorem retainedKernel_stationary (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (p : P) (R : Finset P) (hpR : p ∉ R) :
    Stationary (marginal a p)
      (uniformWeight (Fin (retainedCount S R) ↪ FreeVal a)) (retainedKernel a p R) := by
  by_cases hp : p ∈ S
  · rw [retainedKernel, ite_eq_left hp]
    exact stationary_constant (marginal_probability a hPX p) (retained_probability a hPX R)
  · rw [retainedKernel, ite_eq_right hp, marginal_free a hPX ⟨p, hp⟩]
    have hm : Fintype.card (Fin (retainedCount S R)) < Fintype.card (FreeVal a) := by
      simpa only [Fintype.card_fin] using retained_head_room a hPX ⟨p, hp⟩ R hpR
    exact (InjectionChannel.stationary hm).sourceEmbedding
      (retained_probability a hPX R) (freeValEmbedding a)

theorem retainedKernel_nonneg (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (p : P) (R : Finset P) (hpR : p ∉ R)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (x : X) : 0 ≤ retainedKernel a p R b x := by
  by_cases hp : p ∈ S
  · simp only [retainedKernel, hp, ite_true]; norm_num
  · rw [retainedKernel, ite_eq_right hp]
    apply sourceEmbeddingKernel_nonneg
    apply InjectionChannel.kernel_nonneg
    simpa only [Fintype.card_fin] using retained_head_room a hPX ⟨p, hp⟩ R hpR

theorem retainedKernel_meanZeroBound (a : S ↪ X)
    {k : ℕ} (hn : 0 < Fintype.card X) (hk : Fintype.card P ≤ k)
    (hnk : 4 * k ≤ Fintype.card X) (p : P) (R : Finset P) :
    MeanZeroBound (marginal a p)
      (uniformWeight (Fin (retainedCount S R) ↪ FreeVal a)) (retainedKernel a p R)
      (2 * (k : ℝ) / Fintype.card X) := by
  have hPX : Fintype.card P ≤ Fintype.card X := by omega
  by_cases hp : p ∈ S
  · rw [retainedKernel, ite_eq_left hp]
    exact meanZeroBound_constant _ _ (marginal_probability a hPX p).1 _
  · rw [retainedKernel, ite_eq_right hp, marginal_free a hPX ⟨p, hp⟩]
    have hS : S.card ≤ k := (Finset.card_le_univ S).trans hk
    have hJ : Fintype.card (Fin (retainedCount S R)) ≤ k := by
      simpa only [Fintype.card_fin] using (retainedCount_le_card (S := S) R).trans hk
    exact (channel_meanZeroBound a hn hS hJ hnk).sourceEmbedding (freeValEmbedding a)

end SingletonTransfer.PrescribedInjection
