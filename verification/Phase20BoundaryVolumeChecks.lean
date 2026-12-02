module

public import SingletonTransfer.Regularity.BoundaryVolumes

/-!
Kernel checks for cancellation of outside assignments, extension of an
actual local profile, and uniform volume bounds at a new hierarchy rank.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase20BoundaryVolumeChecks

attribute [local instance] Classical.propDecidable

local instance : DecidableEq (Fin 3) := fun x y => Classical.propDecidable (x = y)

private def unary : Labeling (fun _ : Fin 3 => Fin 3) 1 (fun _ => 1) where
  label _ _ := 0

private theorem unary_regular : RegularCells unary (fun _ => 1) (fun _ => 0) := by
  intro _ X hX hXs _
  omega

private def pair : Finset (Fin 3) := {0, 1}

private def pairProfile : Profile pair 1 (fun _ => 1) :=
  ofAssignment (unary.restrict pair) (fun _ => 0)

private theorem pairProfile_nonempty :
    (labelCell (ofAssignment (unary.restrict pair)) pairProfile).Nonempty := by
  exact ⟨fun _ => 0, (mem_labelCell _ _ _).mpr rfl⟩

-- 1. A realized local profile extends to an actual global assignment.
example : ∃ g : Fin 3 → Fin 3, restrictProfile (ofAssignment unary g) pair = pairProfile := by
  apply exists_global_profile_of_local_fiber_nonempty unary pair pairProfile
  exact ⟨fun _ => 0, (mem_fiber _ _ _).mpr rfl⟩

-- 2. The local profile fibre and the boundary label fibre are the same actual set.
example : labelCell (ofAssignment (unary.restrict pair)) pairProfile =
    fiber (unary.restrict pair) pairProfile :=
  local_labelCell_eq_fiber unary pair pairProfile

-- 3. Rank-one regularity is vacuous, but its counting budget supplies a
-- nontrivial integer lower bound for a two-class boundary at the next rank.
example : 5 ≤ (labelCell (ofAssignment (unary.restrict pair)) pairProfile).card := by
  have h := local_labelCell_volume_pow_of_regularCells unary (fun _ => 1) (fun _ => 0)
    rfl (by intro j hj; simp at hj)
    (by intro X hX hXs; omega)
    (by intro j hj; norm_num)
    unary_regular (σ := 1 / 2) (by norm_num)
    (by simp)
    (n := 3) (fun _ => rfl) pair pairProfile pairProfile_nonempty
  norm_num [card_profile, pair] at h
  have hc : (4 : ℝ) < (labelCell (ofAssignment (unary.restrict pair)) pairProfile).card := by
    linarith
  exact_mod_cast hc

-- 4. The same global count controls a larger actual lower boundary.
example (p : Profile (Fin 3) 1 (fun _ => 1)) :
    (27 / 2 : ℝ) ≤ (lowerDomain (relation unary p) Finset.univ).card := by
  have h := lowerDomain_volume_of_regularCells unary (fun _ => 1) (fun _ => 0)
    rfl (by intro j hj; simp at hj)
    (by intro X hX hXs; omega)
    (by intro j hj; norm_num)
    unary_regular (σ := 1 / 2) (by norm_num)
    (by simp) p Finset.univ
  norm_num [card_profile, LocalVertices] at h
  exact h

-- 5. Removing all outside coordinates leaves an outside multiplicity of one.
example {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    {s : ℕ} {a : ℕ → ℕ} (P : Labeling V s a) (p : Profile I s a) :
    (fiber P p).card ≤ (relation P p Finset.univ).card := by
  have h := card_fiber_le_relation_mul_outside P p Finset.univ
  have hout (F : Fintype (LocalVertices V (Finset.univ \ (Finset.univ : Finset I)))) :
      @Fintype.card _ F = 1 := by
    let : IsEmpty ↥(Finset.univ \ (Finset.univ : Finset I)) :=
      ⟨fun x => (Finset.mem_sdiff.mp x.property).2 (Finset.mem_univ x.val)⟩
    let : Subsingleton (LocalVertices V (Finset.univ \ (Finset.univ : Finset I))) :=
      ⟨fun x y => funext fun i => isEmptyElim i⟩
    let : Nonempty (LocalVertices V (Finset.univ \ (Finset.univ : Finset I))) :=
      ⟨fun i => isEmptyElim i⟩
    let : Fintype (LocalVertices V (Finset.univ \ (Finset.univ : Finset I))) := F
    have hle : Fintype.card (LocalVertices V (Finset.univ \ (Finset.univ : Finset I))) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    have hpos := Fintype.card_pos (α := LocalVertices V (Finset.univ \ (Finset.univ : Finset I)))
    omega
  simpa only [hout, Nat.mul_one] using h

-- 6. A sharp half-volume premise cancels the complete outside factor.
example {I : Type} [Fintype I] {V : I → Type}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {s : ℕ} {a : ℕ → ℕ} (P : Labeling V s a) (p : Profile I s a) (X : Finset I)
    (h : (Fintype.card (∀ i, V i) : ℝ) / 2 ≤ (fiber P p).card) :
    (Fintype.card (LocalVertices V X) : ℝ) / 2 ≤ (relation P p X).card := by
  have hv : (1 / 2 : ℝ) * (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber P p).card := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using h
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using relation_volume_of_fiber_volume P p X hv

end Phase20BoundaryVolumeChecks
