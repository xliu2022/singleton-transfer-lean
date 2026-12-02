module

public import SingletonTransfer.Palette.BlowupEmbeddings
public import SingletonTransfer.Weighted.DenseBox
public import SingletonTransfer.Weighted.FiniteMeanInstances

/-! The exact weighted Jensen lower bound for complete directed blowups. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel

universe u
attribute [local instance] Classical.propDecidable
variable {k h L : ℕ} {V : Type u} [Fintype V]

theorem homBox_iff (P : Palette k (Fin h)) (hP : P.Rainbow) (Q : Palette k V)
    (hL : 0 < L) (x : Fin h × Fin L → V) :
    IsBox (homFunctions P Q) (Function.curry x) ↔ x ∈ homFunctions (P.blowup L) Q := by
  constructor
  · intro hx
    exact mem_homFunctions.mpr
      (blowupHomOfTransversals P Q hP hL x (fun a => mem_homFunctions.mp (hx a))).map_tuple
  · intro hx a
    apply mem_homFunctions.mpr
    intro t ht
    exact mem_homFunctions.mp hx (fun i => (t i,a (t i))) (mem_blowup.mpr ht)

theorem boxMean_homFunctions (P : Palette k (Fin h)) (hP : P.Rainbow)
    (Q : Palette k V) (hL : 0 < L) (μ : V → ℝ) :
    boxMean L μ (indicator (homFunctions P Q)) = homDensity (P.blowup L) Q μ := by
  unfold boxMean
  rw [show boxValue (indicator (homFunctions P Q)) =
      (fun x : Fin h → Fin L → V => if IsBox (homFunctions P Q) x then 1 else 0) from
    funext (boxValue_indicator (homFunctions P Q))]
  rw [homDensity_eq_mean]
  calc
    _ = mean (piWeight (fun _ : Fin h × Fin L => μ))
        (fun x => if IsBox (homFunctions P Q) (Function.curry x) then 1 else 0) :=
      mean_nested_pi_uncurry μ
        (fun x => if IsBox (homFunctions P Q) (Function.curry x) then 1 else 0)
    _ = _ := by
      have he : (fun x : Fin h × Fin L → V =>
          if IsBox (homFunctions P Q) (Function.curry x) then (1 : ℝ) else 0) =
          indicator (homFunctions (P.blowup L) Q) := by
        funext x
        simp only [homBox_iff P hP Q hL x,indicator]
        split_ifs <;> rfl
      rw [he]
      exact mean_instances _ _ _ _

theorem homDensity_blowup_lower (P : Palette k (Fin h)) (hP : P.Rainbow)
    (Q : Palette k V) (hL : 0 < L) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    (homDensity P Q μ)^(L^h) ≤ homDensity (P.blowup L) Q μ := by
  rw [homDensity_eq_mean P Q μ,← boxMean_homFunctions P hP Q hL μ]
  have hn (x : Fin h → V) : 0 ≤ indicator (homFunctions P Q) x := by
    unfold indicator
    split <;> norm_num
  convert pow_mean_le_boxMean hμ (indicator (homFunctions P Q)) hn L using 1
  exact congrArg (fun z : ℝ => z^(L^h)) (mean_instances _ _ _ _)

end SingletonTransfer.Palette
