module

public import SingletonTransfer.Constructions.MixedCSPPadding
public import SingletonTransfer.Constructions.CSPRealizedClauses

/-! Padding loses only the probability of a collision in the full tuple. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP.MixedSystem

open SamplingProbability
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {h : ℕ} {V : Type u} {L : Type v}
  [Fintype V] [Nonempty V] [Fintype L]

omit [Fintype L] in
theorem finiteProb_component_le_padded (C : MixedSystem h V L)
    (σ : V → L) (r : Fin (h+1)) :
    finiteProb (fun x : Fin r.val → V => x ∈ (C r).relations (σ ∘ x)) ≤
      finiteProb (fun x : Fin h → V => x ∈ C.padded.relations (σ ∘ x)) +
        (h : ℝ)^2/Fintype.card V := by
  let P : (Fin r.val → V) → Prop := fun x => x ∈ (C r).relations (σ ∘ x)
  let R : (Fin h → V) → Prop := fun x => x ∈ C.padded.relations (σ ∘ x)
  have hmono : finiteProb (fun x : Fin h → V => P (x ∘ paddingPositions r)) ≤
      finiteProb (fun x : Fin h → V => R x ∨ ¬ Function.Injective x) := by
    apply finiteProb_mono
    intro x hx
    by_cases hi : Function.Injective x
    · exact Or.inl ((mem_padded C _ x).mpr ⟨hi,r,hx⟩)
    · exact Or.inr hi
  have hunion := finiteProb_or_le R (fun x : Fin h → V => ¬ Function.Injective x)
  have hcol : finiteProb (fun x : Fin h → V => ¬ Function.Injective x) ≤
      (h : ℝ)^2/Fintype.card V := by
    simpa only [Fintype.card_fin] using
      (finiteProb_noninjective_le (J := Fin h) (V := V))
  have hreindex : finiteProb P =
      finiteProb (fun x : Fin h → V => P (x ∘ paddingPositions r)) := by
    convert (finiteProb_restrict_injective (paddingPositions r) P).symm using 1 <;>
      exact finiteProb_instances _ _ _ _ _
  exact hreindex.trans_le (hmono.trans (hunion.trans (add_le_add le_rfl hcol)))

theorem violationDensity_component_le_padded (C : MixedSystem h V L)
    (σ : V → L) (r : Fin (h+1)) :
    ((C r).violationCount σ : ℝ)/(Fintype.card V : ℝ)^r.val ≤
      (C.padded.violationCount σ : ℝ)/(Fintype.card V : ℝ)^h +
        (h : ℝ)^2/Fintype.card V := by
  have ht := finiteProb_component_le_padded C σ r
  rw [System.finiteProb_realized,System.finiteProb_realized] at ht
  exact ht

theorem violationDensity_le_padded (C : MixedSystem h V L) (σ : V → L) :
    C.violationDensity σ ≤ ((h : ℝ)+1)*
      ((C.padded.violationCount σ : ℝ)/(Fintype.card V : ℝ)^h +
        (h : ℝ)^2/Fintype.card V) := by
  calc
    _ ≤ ∑ _r : Fin (h+1), ((C.padded.violationCount σ : ℝ)/(Fintype.card V : ℝ)^h +
        (h : ℝ)^2/Fintype.card V) :=
      Finset.sum_le_sum fun r _ => violationDensity_component_le_padded C σ r
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end SingletonTransfer.FiniteCSP.MixedSystem
