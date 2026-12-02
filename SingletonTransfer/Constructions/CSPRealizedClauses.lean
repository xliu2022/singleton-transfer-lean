module

public import SingletonTransfer.Constructions.FiniteCSP
public import SingletonTransfer.Density.SamplingPrefixExistence

/-! Each ordered variable tuple realizes at most one forbidden label tuple. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP.System

open Finset SamplingProbability
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} {L : Type v} [Fintype V] [Fintype L]

theorem violationCount_eq_card_realized (C : System k V L) (σ : V → L) :
    C.violationCount σ = (univ.filter fun x : Fin k → V => x ∈ C.relations (σ ∘ x)).card := by
  classical
  rw [violationCount,← card_sigma]
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hx,hσ⟩ := (mem_violated _ _ _ _).mp (mem_sigma.mp hp).2
    have heq : σ ∘ p.2 = p.1 := funext hσ
    exact mem_filter.mpr ⟨mem_univ _,heq.symm ▸ hx⟩
  · intro p hp q hq hpq
    have hp' := (mem_violated _ _ _ _).mp (mem_sigma.mp hp).2
    have hq' := (mem_violated _ _ _ _).mp (mem_sigma.mp hq).2
    have hlabels : p.1 = q.1 := by
      funext i
      exact (hp'.2 i).symm.trans ((congrArg σ (congrFun hpq i)).trans (hq'.2 i))
    exact Sigma.ext hlabels (heq_of_eq hpq)
  · intro x hx
    refine ⟨⟨σ ∘ x,x⟩,mem_sigma.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact (mem_violated _ _ _ _).mpr ⟨(mem_filter.mp hx).2,fun _ => rfl⟩

theorem finiteProb_realized (C : System k V L) (σ : V → L) :
    finiteProb (fun x : Fin k → V => x ∈ C.relations (σ ∘ x)) =
      (C.violationCount σ : ℝ)/(Fintype.card V : ℝ)^k := by
  classical
  rw [violationCount_eq_card_realized]
  simp only [finiteProb,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

end SingletonTransfer.FiniteCSP.System
