module

public import SingletonTransfer.Constructions.CSPClauseSupports
public import SingletonTransfer.Weighted.PositiveInjectiveSampling

/-! Actual supported injective embeddings of finite linear constraint systems. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Finset FiniteConstraints WeightedKernel
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {J : Type u} {L : Type v} {V : Type w}
  [Fintype J] [Fintype L] [Fintype V] [Nonempty V]

theorem exists_weighted_linear_embedding
    (hk : 0 < k) (D : System k J L) (H : System k V L) (hD : D.IsLinear)
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    {p ζ B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hζ : 0 ≤ ζ)
    (hB : 0 ≤ B) (hmax : ∀ j v, μ j v ≤ B)
    (hR : ∀ c : ActualClause D,
      WeightedRectangleLower μ (clauseSupport D c) (clauseRelation D H c) p ζ)
    (hbudget : (Fintype.card J : ℝ)^2 * B <
      p ^ Fintype.card (ActualClause D) - (Fintype.card (ActualClause D) : ℝ) * ζ) :
    ∃ f : J ↪ V, D.Hom H f ∧ ∀ j, 0 < μ j (f j) := by
  classical
  let P : Empty → (J → V) → Prop := fun b => nomatch b
  let A := clauseSupport D
  let R := clauseRelation D H
  let T : Finset (ActualClause D) := univ
  have hcount := mass_linear_constraints_lower μ hμ
    (fun b : Empty => nomatch b) P (fun b => nomatch b)
    A R (clauseSupport_nonempty hk D) (clauseSupport_linear D hD)
    (fun b => nomatch b) hp0 hp1 hζ hR T
  have hcore : mass (piWeight μ) (solutions (fun x => ∀ b, P b x)) = 1 := by
    have he : solutions (fun x => ∀ b, P b x) = (univ : Finset (J → V)) := by
      ext x
      simp [solutions, P]
    rw [he]
    exact (isProbabilityWeight_pi hμ).2
  rw [hcore, mul_one] at hcount
  change p ^ Fintype.card (ActualClause D) -
    (Fintype.card (ActualClause D) : ℝ) * ζ ≤
      mass (piWeight μ) (constrainedSolutions P A R T) at hcount
  obtain ⟨f,hf,hfinj,hfpos⟩ := exists_supported_injective_of_mass_gt μ hμ hB hmax
    (constrainedSolutions P A R T) (hbudget.trans_le hcount)
  refine ⟨⟨f,hfinj⟩,?_,hfpos⟩
  apply (hom_iff_all_clause_relations D H f).mpr
  intro c
  have hc : (∀ b, P b f) ∧ ∀ e ∈ T, (fun j : A e => f j.val) ∈ R e := by
    simpa only [constrainedSolutions, solutions, mem_filter, mem_univ, true_and] using hf
  exact hc.2 c (mem_univ c)

end SingletonTransfer.FiniteCSP
