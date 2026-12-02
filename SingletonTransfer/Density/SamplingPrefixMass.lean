module

public import SingletonTransfer.Density.SamplingPrefixExistence

/-! A quantitative mass bound for simultaneous injective prefix samples. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

open Finset
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

theorem finiteProb_add_not {Ω : Type u} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    finiteProb P + finiteProb (fun x => ¬ P x) = 1 := by
  rw [finiteProb,finiteProb,← add_div]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset Ω)) P
  rw [← Nat.cast_add,hc,card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem finiteProb_congr {Ω : Type u} [Fintype Ω] {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) : finiteProb P = finiteProb Q :=
  le_antisymm (finiteProb_mono fun x => (h x).mp) (finiteProb_mono fun x => (h x).mpr)

variable {I : Type u} {T : Type v} {V : Type w}
  [Fintype I] [Fintype T] [Fintype V] [Nonempty V]

theorem finiteProb_injective_prefix_lower
    (A : T → (I → V) → Finset V) (P : T → (I → V) → Prop) (m : ℕ)
    {a ε δ : ℝ} (ha1 : a ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hm : 4*((Fintype.card I : ℝ)+1)/ε ≤ m)
    (hA : ∀ t x, P t x → a * Fintype.card V ≤ (A t x).card)
    (hbad : ∀ t, finiteProb (fun x => ¬ P t x) ≤ δ) :
    1 - ((m : ℝ)^2/Fintype.card V +
      (Fintype.card T : ℝ)*(m : ℝ)^Fintype.card I *
        (δ+Real.exp (-ε^2*(m : ℝ)/2))) ≤
    finiteProb (fun f : Fin m → V => Function.Injective f ∧
      ∀ t (e : I ↪ Fin m), (a-ε)*m ≤ (outsideHits e f (A t) : ℝ)) := by
  classical
  let E : (T × (I ↪ Fin m)) → (Fin m → V) → Prop := fun te f =>
    (outsideHits te.2 f (A te.1) : ℝ) < (a-ε)*m
  have hE (te : T × (I ↪ Fin m)) : finiteProb (E te) ≤
      δ + Real.exp (-ε^2*(m : ℝ)/2) :=
    finiteProb_deficient_prefix_le (A te.1) (P te.1) te.2 ha1 hε hε1 hm
      (hA te.1) (hbad te.1)
  have hcard : Fintype.card (I ↪ Fin m) ≤ m ^ Fintype.card I := by
    have h := Fintype.card_le_of_injective (fun e : I ↪ Fin m => (e : I → Fin m))
      (fun e f h => by apply Function.Embedding.ext; intro i; exact congrFun h i)
    simpa only [Fintype.card_fun,Fintype.card_fin] using h
  have hcardR : (Fintype.card (T × (I ↪ Fin m)) : ℝ) ≤
      (Fintype.card T : ℝ)*(m : ℝ)^Fintype.card I := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  have htotal : finiteProb (fun f => ∃ te, E te f) ≤
      (Fintype.card T : ℝ)*(m : ℝ)^Fintype.card I *
        (δ+Real.exp (-ε^2*(m : ℝ)/2)) := by
    calc
      _ ≤ ∑ te, finiteProb (E te) := finiteProb_exists_le E
      _ ≤ ∑ _te : T × (I ↪ Fin m), (δ+Real.exp (-ε^2*(m : ℝ)/2)) :=
        sum_le_sum fun te _ => hE te
      _ = (Fintype.card (T × (I ↪ Fin m)) : ℝ) *
          (δ+Real.exp (-ε^2*(m : ℝ)/2)) := by simp only [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (add_nonneg hδ (Real.exp_pos _).le)
  have hcollision := finiteProb_noninjective_le (J := Fin m) (V := V)
  simp only [Fintype.card_fin] at hcollision
  let Good : (Fin m → V) → Prop := fun f => Function.Injective f ∧
    ∀ t (e : I ↪ Fin m), (a-ε)*m ≤ (outsideHits e f (A t) : ℝ)
  have hnot : (fun f => ¬ Good f) = (fun f => ¬ Function.Injective f ∨ ∃ te, E te f) := by
    funext f
    apply propext
    simp only [Good,not_and_or,not_forall,not_le,E,Prod.exists]
  have hunion := finiteProb_or_le (fun f : Fin m → V => ¬ Function.Injective f)
    (fun f => ∃ te, E te f)
  have hsum : finiteProb Good + finiteProb (fun f : Fin m → V => ¬ Good f) = 1 := by
    convert finiteProb_add_not Good using 1
    exact congrArg₂ (fun x y : ℝ => x+y) (finiteProb_instances _ _ _ _ _)
      (finiteProb_instances _ _ _ _ _)
  have hp : finiteProb (fun f : Fin m → V => ¬ Good f) =
      finiteProb (fun f => ¬ Function.Injective f ∨ ∃ te, E te f) :=
    finiteProb_congr (fun f => Iff.of_eq (congrFun hnot f))
  rw [hp] at hsum
  change _ ≤ finiteProb Good
  linarith only [htotal,hcollision,hunion,hsum]

end SingletonTransfer.SamplingProbability
