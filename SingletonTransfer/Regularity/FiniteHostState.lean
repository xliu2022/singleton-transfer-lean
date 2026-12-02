module

public import SingletonTransfer.Regularity.FixedHostPatchStabilization
public import SingletonTransfer.Regularity.EnergyPartition

/-!
# Actual finite partitions as numerical fixed-host states

Finite relabelling does not change any cell or energy. Consequently a
genuine raw refinement followed by a concrete decoder-error bound supplies
the Step used by the fixed-host stopping theorem, with no energy comparison
introduced as an assumption.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FixedHostState

open WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w} {D : Type z}
  [Fintype A] [Fintype B] [Fintype D] {c : ℕ}

/-- Encode the entire actual finite partition alphabet without changing
the source or forgetting unused labels. -/
def ofPartition (p : X → A) (H : X → Fin c) : FixedHostState X c where
  alphabet := Fintype.card A
  partition := Fintype.equivFin A ∘ p
  source := H

variable [Fintype X] [DecidableEq X]

omit [Fintype B] [Fintype D] [DecidableEq X] in
/-- The numeric representation has precisely the same actual potential. -/
theorem energy_ofPartition (μ : X → ℝ) (p : X → A) (H : X → Fin c) :
    (ofPartition p H).energy μ = partitionColourEnergy μ p H := by
  unfold energy ofPartition partitionColourEnergy
  apply Finset.sum_congr rfl
  intro j _
  exact partitionEnergy_comp_injective μ p _ (Fintype.equivFin A)
    (Fintype.equivFin A).injective

omit [DecidableEq X] in
/-- Exact raw refinement and actual decoder errors create the stopping
theorem's Step. The original source H is the same in all three states. -/
theorem step_ofPartition (μ : X → ℝ)
    (p : X → A) (r : X → B) (q : X → D) (H : X → Fin c)
    (href : p.FactorsThrough r) (decode : D → B) {loss : ℝ}
    (hbudget : 2 * c * mass μ (changedLabels r (decode ∘ q)) ≤ loss) :
    Step μ (ofPartition p H) (ofPartition r H) (ofPartition q H) loss := by
  let code : Fin (Fintype.card D) → Fin (Fintype.card B) :=
    Fintype.equivFin B ∘ decode ∘ (Fintype.equivFin D).symm
  refine ⟨?_, rfl, code, ?_⟩
  · intro x y hxy
    apply congrArg (Fintype.equivFin A)
    apply href
    exact (Fintype.equivFin B).injective hxy
  · have hset : changedLabels (Fintype.equivFin B ∘ r)
        (code ∘ (Fintype.equivFin D ∘ q)) = changedLabels r (decode ∘ q) := by
      ext x
      simp only [mem_changedLabels, code, Function.comp_apply,
        Equiv.symm_apply_apply]
      exact not_congr (Fintype.equivFin B).injective.eq_iff
    have hsame : changedLabels H H = ∅ := by
      ext x
      simp only [mem_changedLabels, ne_self_iff_false, Finset.notMem_empty]
    have hzero : mass μ (changedLabels H H) = 0 := by
      rw [hsame]
      exact Finset.sum_empty
    change 2 * c * mass μ (changedLabels (Fintype.equivFin B ∘ r)
      (code ∘ (Fintype.equivFin D ∘ q))) + 4 * mass μ (changedLabels H H) ≤ loss
    simpa only [hset, hzero, mul_zero, add_zero] using hbudget

end SingletonTransfer.Regularity.FixedHostState
