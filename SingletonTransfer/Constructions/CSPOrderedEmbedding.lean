module

public import SingletonTransfer.Constructions.CSPWeightedEmbedding
public import SingletonTransfer.Weighted.EquivMass

/-! Ordered clause densities supply the actual support-based embedding hypothesis. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Finset FiniteConstraints WeightedKernel

universe u v w
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {J : Type u} {L : Type v} {V : Type w}
  [Fintype V]

theorem clause_weightedRectangleLower
    (D : System k J L) (H : System k V L) (c : ActualClause D)
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    {p ζ : ℝ}
    (hR : ∀ Z : Fin k → Finset V,
      p * mass (piWeight (fun i => μ (c.val.2 i))) (Fintype.piFinset Z) - ζ ≤
        mass (piWeight (fun i => μ (c.val.2 i)))
          (H.relations c.val.1 ∩ Fintype.piFinset Z)) :
    WeightedRectangleLower μ (clauseSupport D c) (clauseRelation D H c) p ζ := by
  classical
  intro Z
  let e := clauseEquiv D c
  let Z' : Fin k → Finset V := fun i => Z (e i)
  have hbox (f : clauseSupport D c → V) :
      f ∈ Fintype.piFinset Z ↔ f ∘ e ∈ Fintype.piFinset Z' := by
    simp only [Fintype.mem_piFinset]
    constructor
    · intro hf i
      exact hf (e i)
    · intro hf j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact hf i
  have hmass := mass_equiv_comp (fun j : clauseSupport D c => μ j.val)
    (fun j => hμ j.val) e (Fintype.piFinset Z) (Fintype.piFinset Z') hbox
  have hrel := mass_equiv_comp (fun j : clauseSupport D c => μ j.val)
    (fun j => hμ j.val) e (clauseRelation D H c ∩ Fintype.piFinset Z)
    (H.relations c.val.1 ∩ Fintype.piFinset Z') (by
      intro f
      simp only [mem_inter, mem_clauseRelation, hbox f]
      rfl)
  rw [hmass, hrel]
  exact hR Z'

variable [Fintype J] [Fintype L] [Nonempty V]

theorem exists_ordered_linear_embedding
    (hk : 0 < k) (D : System k J L) (H : System k V L) (hD : D.IsLinear)
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    {p ζ B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hζ : 0 ≤ ζ)
    (hB : 0 ≤ B) (hmax : ∀ j v, μ j v ≤ B)
    (hR : ∀ c : ActualClause D, ∀ Z : Fin k → Finset V,
      p * mass (piWeight (fun i => μ (c.val.2 i))) (Fintype.piFinset Z) - ζ ≤
        mass (piWeight (fun i => μ (c.val.2 i)))
          (H.relations c.val.1 ∩ Fintype.piFinset Z))
    (hbudget : (Fintype.card J : ℝ)^2 * B <
      p ^ Fintype.card (ActualClause D) - (Fintype.card (ActualClause D) : ℝ) * ζ) :
    ∃ f : J ↪ V, D.Hom H f ∧ ∀ j, 0 < μ j (f j) :=
  exists_weighted_linear_embedding hk D H hD μ hμ hp0 hp1 hζ hB hmax
    (fun c => clause_weightedRectangleLower D H c μ hμ (hR c)) hbudget

end SingletonTransfer.FiniteCSP
