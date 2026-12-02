module

public import SingletonTransfer.Hypergraph.GeneralCodegree
public import SingletonTransfer.Palette.ConditionalSampling
public import SingletonTransfer.Weighted.PairwiseCollisionBound
public import SingletonTransfer.Weighted.FixedFreeSplit

/-! # Actual averaged codegrees control sampling with one prescribed vertex -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open WeightedKernel Reduced.Sampling TestSystem

attribute [local instance] Classical.propDecidable

universe u v

variable {k : ℕ} {A : Type u} {Ω : Type v}
  [Fintype A] [DecidableEq A] [Fintype Ω]

def HasAverageMinCodegree (G : Ω → KGraph k A) (ν : Ω → ℝ) (d : ℝ) : Prop :=
  ∀ U : Finset A, U.card + 1 = k → d ≤ mean ν (fun ω => ((G ω).codegree U : ℝ))

theorem mean_uniform_completion (G : KGraph k A) (f : Fin k)
    (b : OtherPositions f → A) :
    mean (uniformWeight A) (fun x => indicator G.toPalette.tuples (completeTuple f b x)) =
      (G.codegree (prefixEdge f b) : ℝ) / (Fintype.card A : ℝ) := by
  have he (x : A) : indicator G.toPalette.tuples (completeTuple f b x) =
      indicator (G.neighbors (prefixEdge f b)) x := by
    simp only [indicator, mem_toPalette, tupleEdge_completeTuple, mem_neighbors]
  simp_rw [he]
  rw [mean_indicator]
  simp only [mass, uniformWeight, Finset.sum_const, nsmul_eq_mul, mul_one_div, codegree]

theorem mean_fixedSuccess_tuples_lower_of_averageCodegree [Nonempty A]
    (G : Ω → KGraph k A) (hk : 2 ≤ k) {ν : Ω → ℝ}
    (hν : Palette.IsProbabilityWeight ν) {r : ℝ} (hr : 0 ≤ r)
    (hG : HasAverageMinCodegree G ν ((1 - r) * Fintype.card A))
    (i : Fin k) (a : A) :
    1 - r - ((k - 1).choose 2 : ℝ) / (Fintype.card A : ℝ) ≤
      mean ν (fun ω => fixedSuccess (uniformWeight A) (G ω).toPalette.tuples i a) := by
  have hμ : Palette.IsProbabilityWeight (uniformWeight A) := isProbabilityWeight_uniformWeight
  let g : (Fin k → A) → ℝ := fun t => mean ν (fun ω => indicator (G ω).toPalette.tuples t)
  have hg (t : Fin k → A) : 0 ≤ g t := mean_nonneg hν.1
    (fun ω => by unfold indicator; split_ifs <;> norm_num)
  have hmean : mean ν (fun ω => fixedSuccess (uniformWeight A) (G ω).toPalette.tuples i a) =
      mean (fixedWeight (uniformWeight A) i a) g := by
    have he (ω : Ω) : fixedSuccess (uniformWeight A) (G ω).toPalette.tuples i a =
        mean (fixedWeight (uniformWeight A) i a) (indicator (G ω).toPalette.tuples) := by
      rw [mean_indicator]
      rfl
    simp_rw [he]
    exact mean_swap _ _ _
  obtain ⟨f, hif⟩ : ∃ f : Fin k, i ≠ f := by
    let z : Fin k := ⟨0, by omega⟩
    let o : Fin k := ⟨1, by omega⟩
    by_cases hiz : i = z
    · refine ⟨o, ?_⟩
      intro hio
      have hzo : z = o := hiz.symm.trans hio
      have hv := congrArg Fin.val hzo
      change (0 : ℕ) = 1 at hv
      omega
    · exact ⟨z, hiz⟩
  let j : OtherPositions f := ⟨i, hif⟩
  let ω₀ := fixedWeight (uniformWeight A) j a
  let c : (OtherPositions f → A) → ℝ := fun b =>
    mean (uniformWeight A) (fun x => g (completeTuple f b x))
  have hsplit : mean (fixedWeight (uniformWeight A) i a) g = mean ω₀ c := by
    rw [mean_fixedWeight_split_free _ i f hif a g]
    simp only [piSplitAt_fin_eq_completeTuple, ω₀, c, j]
  have hc (b : OtherPositions f → A) :
      1 - r - (if Function.Injective b then (0 : ℝ) else 1) ≤ c b := by
    by_cases hb : Function.Injective b
    · rw [ite_eq_left hb, sub_zero]
      have hcard : (prefixEdge f b).card + 1 = k := by rw [card_prefixEdge f b hb]; omega
      have hdeg := hG (prefixEdge f b) hcard
      have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
      have he : c b = mean ν (fun ω => ((G ω).codegree (prefixEdge f b) : ℝ)) /
          (Fintype.card A : ℝ) := by
        dsimp only [c, g]
        rw [mean_swap]
        simp_rw [mean_uniform_completion]
        simp only [div_eq_mul_inv, mean_mul_const]
      rw [he]
      exact (le_div_iff₀ hn).mpr hdeg
    · rw [ite_eq_right hb]
      have hc0 : 0 ≤ c b := mean_nonneg hμ.1 (fun x => hg (completeTuple f b x))
      linarith
  have hω₀ : Palette.IsProbabilityWeight ω₀ := isProbabilityWeight_fixedWeight hμ j a
  have havg := mean_mono hω₀.1 hc
  rw [mean_sub, mean_const hω₀] at havg
  have hbad := mean_fixed_uniform_noninjective_le j a
  rw [card_otherPositions] at hbad
  have hbad' : mean ω₀ (fun b => if Function.Injective b then (0 : ℝ) else 1) ≤
      ((k - 1).choose 2 : ℝ) / (Fintype.card A : ℝ) := by
    convert hbad using 1
    congr 1
    funext b
    split_ifs <;> rfl
  rw [hmean, hsplit]
  exact (sub_le_sub_left hbad' (1 - r)).trans havg

end SingletonTransfer.KGraph
