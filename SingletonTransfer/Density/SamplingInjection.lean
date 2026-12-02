module

public import SingletonTransfer.Density.FiniteSamplingMoments
public import Mathlib.Logic.Equiv.Set

/-! Exact conditioning on an arbitrary injective list of sample positions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

open Finset
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} {V : Type w}

def Remaining (e : I ↪ J) := {j : J // j ∉ Set.range e}

instance (e : I ↪ J) [Fintype J] : Fintype (Remaining e) :=
  inferInstanceAs (Fintype {j : J // j ∉ Set.range e})

def indexSplit (e : I ↪ J) : I ⊕ Remaining e ≃ J :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl (Remaining e))).trans
    (Equiv.Set.sumCompl (Set.range e))

def splitInjection (e : I ↪ J) :
    (J → V) ≃ (I → V) × (Remaining e → V) :=
  (Equiv.arrowCongr (indexSplit e).symm (Equiv.refl V)).trans
    (Equiv.sumArrowEquivProdArrow I (Remaining e) V)

@[simp] theorem splitInjection_first (e : I ↪ J) (f : J → V) :
    (splitInjection e f).1 = f ∘ e := rfl

@[simp] theorem splitInjection_rest (e : I ↪ J) (f : J → V) :
    (splitInjection e f).2 = fun j => f j.val := rfl

theorem remaining_card [Fintype I] [Fintype J] (e : I ↪ J) :
    Fintype.card (Remaining e) = Fintype.card J - Fintype.card I := by
  have h := Fintype.card_congr (indexSplit e)
  rw [Fintype.card_sum] at h
  omega

theorem remaining_count_le [Fintype J] (e : I ↪ J) (f : J → V)
    (P : V → Prop) [DecidablePred P] :
    (univ.filter (fun j : Remaining e => P (f j.val))).card ≤
      (univ.filter (fun j : J => P (f j))).card := by
  apply card_le_card_of_injOn Subtype.val
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  · intro j _ l _ h
    exact Subtype.ext h

theorem finiteProb_restrict_injective [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (e : I ↪ J) (P : (I → V) → Prop) [DecidablePred P] :
    finiteProb (fun f : J → V => P (f ∘ e)) = finiteProb P := by
  have h := finiteProb_equiv (splitInjection (V := V) e)
    (fun p : (I → V) × (Remaining e → V) => P p.1)
  change finiteProb (fun f : J → V => P (f ∘ e)) = _ at h
  exact h.trans (finiteProb_prod_fst P)

theorem finiteProb_noninjective_le [Fintype J] [DecidableEq J]
    [Fintype V] [Nonempty V] :
    finiteProb (fun f : J → V => ¬ Function.Injective f) ≤
      (Fintype.card J : ℝ)^2 / Fintype.card V := by
  let P : (J × J) → (J → V) → Prop := fun ij f => ij.1 ≠ ij.2 ∧ f ij.1 = f ij.2
  have he : finiteProb (fun f : J → V => ¬ Function.Injective f) =
      finiteProb (fun f => ∃ ij, P ij f) := by
    congr 1
    funext f
    apply propext
    simp only [Function.not_injective_iff, Prod.exists, P]
    constructor
    · rintro ⟨i,j,hij,hne⟩
      exact ⟨i,j,hne,hij⟩
    · rintro ⟨i,j,hne,hij⟩
      exact ⟨i,j,hij,hne⟩
  have hb (ij : J × J) : finiteProb (P ij) ≤ 1 / (Fintype.card V : ℝ) := by
    by_cases hij : ij.1 = ij.2
    · simp only [P, hij, ne_eq, not_true_eq_false, false_and, finiteProb,
        filter_false, card_empty, Nat.cast_zero, zero_div]
      positivity
    · have h := finiteProb_collision (V := V) hij
      simpa only [P, hij, ne_eq, not_false_eq_true, true_and] using h.le
  rw [he]
  calc
    _ ≤ ∑ ij, finiteProb (P ij) := finiteProb_exists_le P
    _ ≤ ∑ _ij : J × J, 1 / (Fintype.card V : ℝ) := sum_le_sum fun ij _ => hb ij
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]; ring

end SingletonTransfer.SamplingProbability
