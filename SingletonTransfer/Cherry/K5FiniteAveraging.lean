module

public import SingletonTransfer.Cherry.K5Holes
public import SingletonTransfer.Weighted.FiniteRounding

/-! Actual simultaneous column choices and weighted double-occurrence counting. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open WeightedKernel
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {T : Type u} {J : Type v} {X : Type w}

theorem event_pi [Fintype T] [DecidableEq T] [Fintype X]
    (μ : T → X → ℝ) (P : T → X → Prop) :
    event (piWeight μ) (fun x => ∀ t, P t (x t)) = ∏ t, event (μ t) (P t) := by
  have hind (x : T → X) : (@ite ℝ (∀ t, P t (x t)) (Classical.propDecidable _) 1 0) =
      ∏ t, (if P t (x t) then (1 : ℝ) else 0) := by
    simp only [Fintype.prod_ite_zero, Finset.prod_const_one]
    split_ifs <;> rfl
  unfold event
  simp_rw [hind]
  exact mean_pi_product μ (fun t x => if P t x then (1 : ℝ) else 0)

theorem mean_card_filter [DecidableEq J] [Fintype X]
    (μ : X → ℝ) (K : Finset J) (P : J → X → Prop)
    [∀ x, DecidablePred (fun j => P j x)] :
    mean μ (fun x => ((K.filter (fun j => P j x)).card : ℝ)) =
      ∑ j ∈ K, event μ (P j) := by
  simp only [Finset.natCast_card_filter,event,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  split_ifs <;> rfl

theorem exists_common_columns [Fintype T] [DecidableEq T] [DecidableEq J] [Fintype X]
    (μ : X → ℝ) (hμ : Palette.IsProbabilityWeight μ) (K : Finset J)
    (P : T → J → X → Prop) {d : ℝ} (hd : 0 ≤ d)
    (hP : ∀ t j, j ∈ K → d ≤ event μ (P t j)) :
    ∃ x : T → X, d ^ Fintype.card T * (K.card : ℝ) ≤
      ((K.filter (fun j => ∀ t, P t j (x t))).card : ℝ) := by
  have hmean : d ^ Fintype.card T * (K.card : ℝ) ≤
      mean (piWeight (fun _ : T => μ))
        (fun x => ((K.filter (fun j => ∀ t, P t j (x t))).card : ℝ)) := by
    rw [mean_card_filter]
    calc
      d ^ Fintype.card T * (K.card : ℝ) = ∑ _j ∈ K, d ^ Fintype.card T := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [event_pi]
        have hp := Finset.prod_le_prod₀ (fun _t (_ht : _ ∈ (Finset.univ : Finset T)) => hd)
          (fun t _ => hP t j hj)
        simpa only [Finset.prod_const, Finset.card_univ] using hp
  obtain ⟨x,_hx,hx⟩ := exists_pos_weight_of_le_mean
    (isProbabilityWeight_pi (fun _ : T => hμ)) hmean
  exact ⟨x,hx⟩

theorem exists_two_events [DecidableEq J] [Fintype X]
    (μ : X → ℝ) (hμ : Palette.IsProbabilityWeight μ) (K : Finset J)
    (P : J → X → Prop) (h : 1 < ∑ j ∈ K, event μ (P j)) :
    ∃ x, ∃ i ∈ K, ∃ j ∈ K, i ≠ j ∧ P i x ∧ P j x := by
  rw [← mean_card_filter μ K P] at h
  obtain ⟨x,_hx,hcard⟩ := exists_pos_weight_of_lt_mean hμ h
  have hnat : 1 < (K.filter (fun j => P j x)).card := by exact_mod_cast hcard
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hnat
  exact ⟨x,i,(Finset.mem_filter.mp hi).1,j,(Finset.mem_filter.mp hj).1,hij,
    (Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩

end SingletonTransfer.Cherry.K5Averaging
