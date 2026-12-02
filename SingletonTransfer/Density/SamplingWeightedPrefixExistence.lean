module

public import SingletonTransfer.Density.SamplingWeightedPrefixConditional
public import SingletonTransfer.Density.SamplingPrefixExistence

/-!
# One actual injection preserving all weighted prefix tests

Completion weights may take arbitrary real values in the unit interval.
The explicit union budget controls every labelled prefix simultaneously;
fixed neighborhood indicators are included by weights that ignore their
prefix argument. The original host vertices are sampled injectively.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

open Finset
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {I : Type u} {T : Type v} {V : Type w}
  [Fintype I] [Fintype T] [Fintype V] [Nonempty V]

theorem finiteProb_deficient_weighted_prefix_le
    (w : (I → V) → V → ℝ) (hw : ∀ x v, w x v ∈ Set.Icc (0 : ℝ) 1)
    (P : (I → V) → Prop) {m : ℕ} (e : I ↪ Fin m)
    {a ε δ : ℝ} (ha1 : a ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 4*((Fintype.card I : ℝ)+1)/ε ≤ m)
    (hA : ∀ x, P x → a ≤ finiteMean (w x))
    (hbad : finiteProb (fun x => ¬ P x) ≤ δ) :
    finiteProb (fun f : Fin m → V => (outsideWeight e f w : ℝ) < (a-ε)*m) ≤
      δ + Real.exp (-ε^2*(m : ℝ)/2) := by
  classical
  have hm' : 4*((Fintype.card I : ℝ)+1)/ε ≤ Fintype.card (Fin m) := by
    simpa only [Fintype.card_fin] using hm
  have htail := finiteProb_deficient_weighted_prefix w hw P e ha1 hε hε1 hm' hA
  simp only [Fintype.card_fin] at htail
  have hunion := finiteProb_or_le (fun f : Fin m → V => ¬ P (f ∘ e))
    (fun f => P (f ∘ e) ∧ (outsideWeight e f w : ℝ) < (a-ε)*m)
  have hres : finiteProb (fun f : Fin m → V => ¬ P (f ∘ e)) =
      finiteProb (fun x => ¬ P x) := by
    convert finiteProb_restrict_injective e (fun x => ¬ P x) using 1
    exact finiteProb_instances _ _ _ _ _
  rw [hres] at hunion
  have hmono : finiteProb (fun f : Fin m → V => (outsideWeight e f w : ℝ) < (a-ε)*m) ≤
      finiteProb (fun f : Fin m → V => (¬ P (f ∘ e)) ∨
        (P (f ∘ e) ∧ (outsideWeight e f w : ℝ) < (a-ε)*m)) := by
    apply finiteProb_mono
    intro f hf
    by_cases hp : P (f ∘ e)
    · exact Or.inr ⟨hp,hf⟩
    · exact Or.inl hp
  calc
    _ ≤ finiteProb (fun f : Fin m → V => ¬ P (f ∘ e) ∨
        (P (f ∘ e) ∧ (outsideWeight e f w : ℝ) < (a-ε)*m)) := hmono
    _ ≤ finiteProb (fun x => ¬ P x) + finiteProb (fun f : Fin m → V =>
        P (f ∘ e) ∧ (outsideWeight e f w : ℝ) < (a-ε)*m) := by
      convert hunion using 1
    _ ≤ _ := add_le_add hbad (by convert htail using 1; exact finiteProb_instances _ _ _ _ _)

theorem exists_injective_weighted_prefix_sample
    (w : T → (I → V) → V → ℝ) (hw : ∀ t x v, w t x v ∈ Set.Icc (0 : ℝ) 1)
    (P : T → (I → V) → Prop) (m : ℕ)
    {a ε δ : ℝ} (ha1 : a ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hm : 4*((Fintype.card I : ℝ)+1)/ε ≤ m)
    (hA : ∀ t x, P t x → a ≤ finiteMean (w t x))
    (hbad : ∀ t, finiteProb (fun x => ¬ P t x) ≤ δ)
    (hbudget : (m : ℝ)^2 / Fintype.card V +
      (Fintype.card T : ℝ)*(m : ℝ)^Fintype.card I *
        (δ + Real.exp (-ε^2*(m : ℝ)/2)) < 1) :
    ∃ f : Fin m ↪ V, ∀ t (e : I ↪ Fin m),
      (a-ε)*m ≤ (outsideWeight e f (w t) : ℝ) := by
  classical
  let E : (T × (I ↪ Fin m)) → (Fin m → V) → Prop := fun te f =>
    (outsideWeight te.2 f (w te.1) : ℝ) < (a-ε)*m
  have hE (te : T × (I ↪ Fin m)) : finiteProb (E te) ≤
      δ + Real.exp (-ε^2*(m : ℝ)/2) :=
    finiteProb_deficient_weighted_prefix_le (w te.1) (hw te.1) (P te.1) te.2 ha1 hε hε1 hm
      (hA te.1) (hbad te.1)
  have hcard : Fintype.card (I ↪ Fin m) ≤ m ^ Fintype.card I := by
    have h := Fintype.card_le_of_injective (fun e : I ↪ Fin m => (e : I → Fin m))
      (fun e f h => by apply Function.Embedding.ext; intro i; exact congrFun h i)
    simpa only [Fintype.card_fun, Fintype.card_fin] using h
  have hcardR : (Fintype.card (T × (I ↪ Fin m)) : ℝ) ≤
      (Fintype.card T : ℝ)*(m : ℝ)^Fintype.card I := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  have htotal : finiteProb (fun f => ∃ te, E te f) ≤
      (Fintype.card T : ℝ)*(m : ℝ)^Fintype.card I *
        (δ + Real.exp (-ε^2*(m : ℝ)/2)) := by
    calc
      _ ≤ ∑ te, finiteProb (E te) := finiteProb_exists_le E
      _ ≤ ∑ _te : T × (I ↪ Fin m), (δ + Real.exp (-ε^2*(m : ℝ)/2)) :=
        sum_le_sum fun te _ => hE te
      _ = (Fintype.card (T × (I ↪ Fin m)) : ℝ) *
          (δ + Real.exp (-ε^2*(m : ℝ)/2)) := by simp only [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (add_nonneg hδ (Real.exp_pos _).le)
  have hcollision := finiteProb_noninjective_le (J := Fin m) (V := V)
  simp only [Fintype.card_fin] at hcollision
  let Bad : (Fin m → V) → Prop := fun f => ¬ Function.Injective f ∨ ∃ te, E te f
  have hBad : finiteProb Bad < 1 := by
    have h := finiteProb_or_le (fun f : Fin m → V => ¬ Function.Injective f)
      (fun f => ∃ te, E te f)
    change finiteProb Bad ≤ _ at h
    linarith only [h,hcollision,htotal,hbudget]
  obtain ⟨f,hf⟩ := exists_not_of_finiteProb_lt_one Bad hBad
  have hf' := not_or.mp hf
  refine ⟨⟨f,not_not.mp hf'.1⟩,?_⟩
  intro t e
  exact le_of_not_gt (fun h => hf'.2 ⟨(t,e),h⟩)

end SingletonTransfer.SamplingProbability
