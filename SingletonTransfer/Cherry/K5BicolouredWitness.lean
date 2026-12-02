module

public import SingletonTransfer.Cherry.K5FirstSelection
public import SingletonTransfer.Cherry.K5SecondSelection

/-! A simultaneous witness of all ten edges from monochromatic class degrees. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.BicolouredFiveModel

open WeightedKernel Palette K5Averaging

universe u v
attribute [local instance] Classical.propDecidable
variable {B : Fin 5 → Type u} {R : Fin 5 → Type v}
  [∀ i, Fintype (B i)] [∀ i, Fintype (R i)]

theorem exists_witness (S : BicolouredFiveModel B R) {a b : ℝ}
    (hdeg : S.Degrees a b) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hgrid : 2 < 2*a+b) (hfinal : a+b < a^2+b^2+a*b) :
    Nonempty S.Witness := by
  obtain ⟨r14, _, h145⟩ := exists_column_event_ge
    (isProbabilityWeight_prod (S.blueProbability 4) (S.blueProbability 3))
    (S.redProbability 3) (fun x r14 => S.edge145 r14 x.1 x.2)
    (fun x => hdeg.degree145 x.1 x.2)
  obtain ⟨b12, b34, r13, r24, h124, h134, hcommon⟩ :=
    S.exists_first_four hdeg ha hb1 (by linarith only [ha1, hgrid]) r14
  obtain ⟨b15, b45, r25, r35, h125, h135, h145, h245, h345⟩ :=
    S.exists_last_four hdeg hb hgrid b12 b34 r13 r24 r14 h145
  have hclose : 1 < (1-(1-b)/a)*b+a := by
    have hid : a*((1-(1-b)/a)*b+a-1) = a^2+b^2+a*b-a-b := by
      field_simp [ha.ne']
      ring
    have hp : 0 < a*((1-(1-b)/a)*b+a-1) := by rw [hid]; linarith only [hfinal]
    have hpos : 0 < (1-(1-b)/a)*b+a-1 := (mul_pos_iff_of_pos_left ha).mp hp
    linarith only [hpos]
  obtain ⟨b23, h123234, h235⟩ := exists_of_event_add_gt_one (S.blueProbability 1)
    (P := fun b23 => S.edge123 b12 r13 b23 ∧ S.edge234 b23 r24 b34)
    (Q := fun b23 => S.edge235 b23 r25 r35)
    (by linarith only [hclose, hcommon, hdeg.degree235 r25 r35])
  exact ⟨{
    blue12 := b12, blue23 := b23, blue34 := b34, blue45 := b45, blue15 := b15
    red13 := r13, red24 := r24, red35 := r35, red14 := r14, red25 := r25
    edge123 := h123234.1, edge124 := h124, edge125 := h125, edge134 := h134
    edge135 := h135, edge145 := h145, edge234 := h123234.2, edge235 := h235
    edge245 := h245, edge345 := h345 }⟩

end SingletonTransfer.Cherry.BicolouredFiveModel
