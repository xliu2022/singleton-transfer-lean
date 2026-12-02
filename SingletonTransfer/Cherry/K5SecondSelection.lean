module

public import SingletonTransfer.Cherry.K5BicolouredModel

/-! The two large candidate grids intersect the selected 145-neighbourhood. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.BicolouredFiveModel

open WeightedKernel Palette K5Averaging

universe u v
attribute [local instance] Classical.propDecidable
variable {B : Fin 5 → Type u} {R : Fin 5 → Type v}
  [∀ i, Fintype (B i)] [∀ i, Fintype (R i)]

theorem exists_last_four (S : BicolouredFiveModel B R) {a b : ℝ}
    (hdeg : S.Degrees a b) (hb : 0 < b) (hab : 2 < 2*a+b)
    (b12 : B 0) (b34 : B 2) (r13 : R 0) (r24 : R 1) (r14 : R 3)
    (h145 : b ≤ event (prodWeight (S.blueWeight 4) (S.blueWeight 3))
      (fun x => S.edge145 r14 x.1 x.2)) :
    ∃ (b15 : B 4) (b45 : B 3) (r25 : R 4) (r35 : R 2),
      S.edge125 b12 b15 r25 ∧ S.edge135 r13 b15 r35 ∧
      S.edge145 r14 b15 b45 ∧ S.edge245 r24 r25 b45 ∧ S.edge345 b34 r35 b45 := by
  let G₁ (x : B 4) (y : B 3) : Prop :=
    ∃ r25, S.edge125 b12 x r25 ∧ S.edge245 r24 r25 y
  let G₂ (x : B 4) (y : B 3) : Prop :=
    ∃ r35, S.edge135 r13 x r35 ∧ S.edge345 b34 r35 y
  have hG₁ : a ≤ event (prodWeight (S.blueWeight 4) (S.blueWeight 3))
      (fun x => G₁ x.1 x.2) := by
    apply event_pair_lower_of_rows (S.blueProbability 4)
    intro b15
    obtain ⟨r25, hr25⟩ := exists_of_event_pos (hb.trans_le (hdeg.degree125 b12 b15))
    exact (hdeg.degree245 r24 r25).trans
      (event_mono (S.blueProbability 3).1 (fun b45 h => ⟨r25, hr25, h⟩))
  have hG₂ : a ≤ event (prodWeight (S.blueWeight 4) (S.blueWeight 3))
      (fun x => G₂ x.1 x.2) := by
    apply event_pair_lower_of_columns (S.blueProbability 3)
    intro b45
    obtain ⟨r35, hr35⟩ := exists_of_event_pos (hb.trans_le (hdeg.degree345 b34 b45))
    exact (hdeg.degree135 r13 r35).trans
      (event_mono (S.blueProbability 4).1 (fun b15 h => ⟨r35, h, hr35⟩))
  obtain ⟨⟨b15, b45⟩, h1, h2, h3⟩ := exists_of_three_events_gt_two
    (isProbabilityWeight_prod (S.blueProbability 4) (S.blueProbability 3))
    (P := fun x => G₁ x.1 x.2) (Q := fun x => G₂ x.1 x.2)
    (R := fun x => S.edge145 r14 x.1 x.2) (by linarith only [hG₁, hG₂, h145, hab])
  obtain ⟨r25, h125, h245⟩ := h1
  obtain ⟨r35, h135, h345⟩ := h2
  exact ⟨b15, b45, r25, r35, h125, h135, h3, h245, h345⟩

end SingletonTransfer.Cherry.BicolouredFiveModel
