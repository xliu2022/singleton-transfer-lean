module

public import SingletonTransfer.Density.SamplingProbability
public import SingletonTransfer.Density.SamplingPair
public import SingletonTransfer.Density.SamplingBounds

/-! Pair conditioning, using the finite product decomposition of the sample space. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]

/-- A prescribed pair has an exponentially small chance of a codegree deficit,
provided that its two sampled vertices are distinct. -/
theorem finiteProb_deficient_pair (A : V → V → Finset V) {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) {a ε : ℝ}
    (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he0 : 0 < ε) (he1 : ε ≤ 1)
    (hm : 4 / ε ≤ (m : ℝ))
    (hA : ∀ u v, u ≠ v → a * Fintype.card V ≤ (A u v).card) :
    finiteProb (fun f : Fin m → V => f i ≠ f j ∧
      ((Finset.univ.filter (fun k => f k ∈ A (f i) (f j))).card : ℝ) <
        (a - ε) * (m : ℝ)) ≤ Real.exp (-ε ^ 2 * (m : ℝ) / 2) := by
  classical
  let P : (V × V) → (Rest i j → V) → Prop := fun uv g => uv.1 ≠ uv.2 ∧
    ((Finset.univ.filter (fun k => g k ∈ A uv.1 uv.2)).card : ℝ) <
      (a - ε) * (m : ℝ)
  have hm4 := (SamplingBounds.pair_parameters he0 he1 hm).1
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ m by linarith)
  have hrest : (Fintype.card (Rest i j) : ℝ) = (m : ℝ) - 2 := by
    rw [rest_card hij,Fintype.card_fin,Nat.cast_sub hm2,Nat.cast_ofNat]
  calc
    finiteProb (fun f : Fin m → V => f i ≠ f j ∧
      ((Finset.univ.filter (fun k => f k ∈ A (f i) (f j))).card : ℝ) <
        (a - ε) * (m : ℝ)) ≤
      finiteProb (fun f : Fin m → V => P (f i,f j) (fun k => f k.val)) := by
        apply finiteProb_mono
        intro f hf
        refine ⟨hf.1,lt_of_le_of_lt ?_ hf.2⟩
        exact_mod_cast rest_count_le i j f (fun v => v ∈ A (f i) (f j))
    _ = finiteProb (fun p : (V × V) × (Rest i j → V) => P p.1 p.2) :=
      finiteProb_equiv (splitPair hij) (fun p => P p.1 p.2)
    _ ≤ Real.exp (-ε ^ 2 * (m : ℝ) / 2) := by
      apply finiteProb_prod_le P
      intro uv
      by_cases huv : uv.1 ≠ uv.2
      · have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        have hpa : a ≤ (A uv.1 uv.2).card / (Fintype.card V : ℝ) :=
          (le_div_iff₀ hn).mpr (hA uv.1 uv.2 huv)
        have hmono : finiteProb (P uv) ≤
            finiteProb (fun g : Rest i j → V => ε * (m : ℝ) / 2 ≤
              (Fintype.card (Rest i j) : ℝ) *
                ((A uv.1 uv.2).card / (Fintype.card V : ℝ)) -
                ((Finset.univ.filter (fun k => g k ∈ A uv.1 uv.2)).card : ℝ)) := by
          apply finiteProb_mono
          intro g hg
          rw [hrest]
          exact SamplingBounds.pair_mean_margin ha1 hpa he0 he1 hm hg.2
        have ht := finiteProb_hits_lower_tail (ι := Rest i j) (A uv.1 uv.2)
          (show 0 ≤ ε * (m : ℝ) / 2 by positivity)
        rw [hrest] at hmono ht
        exact hmono.trans (ht.trans (SamplingBounds.pair_tail_exponent he0 he1 hm))
      · simp only [P,huv,false_and,finiteProb,Finset.filter_false,Finset.card_empty,
          Nat.cast_zero,zero_div]
        exact (Real.exp_pos _).le

end SingletonTransfer.SamplingProbability
