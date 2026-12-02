module

public import SingletonTransfer.Regularity.FaceRefinementEnergy

/-!
# Simultaneous face refinement for finitely many witness families

Witnesses indexed by any finite type are concatenated into one family of
face-membership bits. The same refinement measures each constituent witness
and remembers the old profile, including its restriction to any old cell.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {J : Type w} [Fintype J]

/-- Concatenate a finite family of `q`-tuples of actual face tests. -/
def familyWitnesses
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) (t : Fin (Fintype.card (J × Fin q))) :
    Finset (LocalVertices V X.val) :=
  let jt := (Fintype.equivFin (J × Fin q)).symm t
  S jt.1 X jt.2

omit [LinearOrder I] [∀ i, Fintype (V i)] in
@[simp] theorem familyWitnesses_apply
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) (j : J) (t : Fin q) :
    familyWitnesses S X ((Fintype.equivFin (J × Fin q)) (j, t)) = S j X t := by
  simp only [familyWitnesses, Equiv.symm_apply_apply]

variable (P : FacePartition k I V)

/-- One genuine face partition simultaneously refining every witness family. -/
def refineWitnessFamily
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val)) :
    FacePartition k I V := P.refineWitnesses (familyWitnesses S)

theorem refineWitnessFamily_size_le
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) :
    (P.refineWitnessFamily S).size X ≤ P.size X * 2 ^ (Fintype.card J * q) := by
  simpa only [refineWitnessFamily, Fintype.card_prod, Fintype.card_fin] using
    P.refineWitnesses_size_le (familyWitnesses S) X

theorem refineWitnessFamily_refines
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val)) :
    (P.refineWitnessFamily S).Refines P :=
  P.refineWitnesses_refines (familyWitnesses S)

theorem witnessFamily_membership_factors_profile
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (j : J) (e : Face k I) :
    (fun a => decide (a ∈ witnessUnion (S j) e)).FactorsThrough
      ((P.refineWitnessFamily S).profile e) := by
  let σ : Fin q → Fin (Fintype.card (J × Fin q)) :=
    fun t => Fintype.equivFin (J × Fin q) (j, t)
  have h := P.witnessUnion_reindex_membership_factors (familyWitnesses S) σ e
  have hS : (fun X t => familyWitnesses S X (σ t)) = S j := by
    funext X t
    exact familyWitnesses_apply S X j t
  rw [hS] at h
  exact h

theorem witnessFamily_indicator_factors_profile
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (j : J) (e : Face k I) :
    (indicator (witnessUnion (S j) e)).FactorsThrough
      ((P.refineWitnessFamily S).profile e) := by
  let σ : Fin q → Fin (Fintype.card (J × Fin q)) :=
    fun t => Fintype.equivFin (J × Fin q) (j, t)
  have h := P.witnessUnion_reindex_indicator_factors_profile (familyWitnesses S) σ e
  have hS : (fun X t => familyWitnesses S X (σ t)) = S j := by
    funext X t
    exact familyWitnesses_apply S X j t
  rw [hS] at h
  exact h

theorem witnessFamily_inter_cell_indicator_factors_profile
    (S : J → ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (j : J) (e : Face k I) (p : P.Profile e) :
    (indicator (witnessUnion (S j) e ∩ P.cell e p)).FactorsThrough
      ((P.refineWitnessFamily S).profile e) := by
  intro a b h
  have hm := decide_eq_decide.mp (P.witnessFamily_membership_factors_profile S j e h)
  have hp := (P.refineWitnessFamily_refines S).profile_factors e h
  simp only [indicator, Finset.mem_inter, mem_cell, hm, hp]

end SingletonTransfer.Regularity.FacePartition
