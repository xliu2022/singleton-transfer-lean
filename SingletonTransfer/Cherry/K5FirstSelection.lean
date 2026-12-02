module

public import SingletonTransfer.Cherry.K5BicolouredModel

/-! The four first neighbours, with a large common blue 23-neighbourhood. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.BicolouredFiveModel

open WeightedKernel Palette K5Averaging

universe u v
attribute [local instance] Classical.propDecidable
variable {B : Fin 5 → Type u} {R : Fin 5 → Type v}
  [∀ i, Fintype (B i)] [∀ i, Fintype (R i)]

theorem exists_first_four (S : BicolouredFiveModel B R) {a b : ℝ}
    (hdeg : S.Degrees a b) (ha : 0 < a)
    (hb1 : b ≤ 1) (hab : 1 ≤ a+b) (r14 : R 3) :
    ∃ (b12 : B 0) (b34 : B 2) (r13 : R 0) (r24 : R 1),
      S.edge124 b12 r14 r24 ∧ S.edge134 r13 r14 b34 ∧
      (1-(1-b)/a)*b ≤ event (S.blueWeight 1)
        (fun b23 => S.edge123 b12 r13 b23 ∧ S.edge234 b23 r24 b34) := by
  obtain ⟨b34, _, hC⟩ := exists_column_event_ge
    (S.redProbability 0) (S.blueProbability 2)
    (fun r13 b34 => S.edge134 r13 r14 b34)
    (fun r13 => hdeg.degree134 r13 r14)
  obtain ⟨r24, _, hD⟩ := exists_column_event_ge
    (S.blueProbability 1) (S.redProbability 1)
    (fun b23 r24 => S.edge234 b23 r24 b34)
    (fun b23 => hdeg.degree234 b23 b34)
  obtain ⟨b12, h124⟩ := exists_of_event_pos (ha.trans_le (hdeg.degree124 r14 r24))
  have hCpos : 0 < event (S.redWeight 0) (fun r13 => S.edge134 r13 r14 b34) :=
    ha.trans_le hC
  have hL : 0 ≤ 1-(1-b)/a := by
    have hdiv : (1-b)/a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
    linarith
  obtain ⟨r13, h134, hcommon⟩ := exists_conditioned_common
    (S.redProbability 0) (S.blueProbability 1)
    (fun r13 => S.edge134 r13 r14 b34)
    (fun b23 => S.edge234 b23 r24 b34)
    (fun r13 b23 => S.edge123 b12 r13 b23) hCpos
    (fun b23 _ => event_condition_lower (S.redProbability 0)
      (fun r13 => S.edge134 r13 r14 b34)
      (fun r13 => S.edge123 b12 r13 b23) ha hb1 hC (hdeg.degree123 b12 b23))
  refine ⟨b12, b34, r13, r24, h124, h134, ?_⟩
  have hprod := mul_le_mul_of_nonneg_left hD hL
  have he := event_congr (S.blueWeight 1)
    (P := fun b23 => S.edge234 b23 r24 b34 ∧ S.edge123 b12 r13 b23)
    (Q := fun b23 => S.edge123 b12 r13 b23 ∧ S.edge234 b23 r24 b34)
    (fun _ => and_comm)
  exact (hprod.trans hcommon).trans_eq he

end SingletonTransfer.Cherry.BicolouredFiveModel
