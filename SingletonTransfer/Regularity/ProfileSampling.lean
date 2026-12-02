module

public import SingletonTransfer.Regularity.AssignmentFibers
public import SingletonTransfer.Regularity.BalancedProfileMass
public import SingletonTransfer.Reduced.SamplingProducts
public import Mathlib.Logic.Equiv.Set

/-!
# Uniform marginals for actual coordinate restrictions

All sampling is uniform on a finite product of nonempty label types.
Splitting into selected and unselected coordinates proves the marginal
identity. Injective reindexing and bijective relabeling therefore preserve
the uniform distribution on the selected local profiles.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ProfileSampling

open scoped BigOperators
open Reduced.Sampling WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J] {V : J → Type v}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]

/-- Restricting a uniform independent assignment to an arbitrary set of
coordinates gives the uniform assignment on those coordinates. -/
theorem average_subtype_restrict (S : J → Prop)
    (g : (∀ j : {j // S j}, V j.val) → ℝ) :
    average (fun x : ∀ j, V j => g (fun j => x j.val)) = average g := by
  have h := average_equiv (Equiv.piEquivPiSubtypeProd S V)
    (fun p : (∀ j : {j // S j}, V j.val) × (∀ j : {j // ¬ S j}, V j.val) => g p.1)
  rw [average_prod] at h
  simpa only [Equiv.piEquivPiSubtypeProd_apply, average_const] using h

/-- Finite-set restriction in the actual-assignment notation. -/
theorem average_restrict (S : Finset J) (g : LocalVertices V S → ℝ) :
    average (fun x : ∀ j, V j => g (LocalVertices.globalRestrict x S)) =
      average g := by
  convert average_subtype_restrict (fun j => j ∈ S) g using 1 <;> congr 1
  exact Subsingleton.elim _ _

variable {A : Type w} [Fintype A]

/-- Uniform marginals along any injective choice of coordinates. -/
theorem average_reindex (e : A ↪ J) (g : (∀ i : A, V (e i)) → ℝ) :
    average (fun x : ∀ j, V j => g (fun i => x (e i))) = average g := by
  let er : A ≃ Set.range e := Equiv.ofInjective e e.injective
  let E := (Equiv.piCongrLeft (fun j : Set.range e => V j.val) er).symm
  have h := average_subtype_restrict (fun j => j ∈ Set.range e)
    (fun y => g (E y))
  have hE := average_equiv E g
  apply h.trans
  convert hE using 1 <;> congr 1
  exact Subsingleton.elim _ _

variable {W : A → Type z} [∀ i, Fintype (W i)]

/-- Coordinatewise equivalences, including casts between finite labels,
preserve the exact uniform marginal. -/
theorem average_reindex_equiv (e : A ↪ J) (label : ∀ i, V (e i) ≃ W i)
    (g : (∀ i, W i) → ℝ) :
    average (fun x : ∀ j, V j => g (fun i => label i (x (e i)))) = average g := by
  calc
    _ = average (fun y : ∀ i, V (e i) => g (fun i => label i (y i))) :=
      average_reindex e _
    _ = _ := average_equiv (Equiv.piCongrRight label) g

/-- The same marginal identity under the product of uniform label weights. -/
theorem mean_uniform_reindex_equiv (e : A ↪ J) (label : ∀ i, V (e i) ≃ W i)
    (g : (∀ i, W i) → ℝ) :
    mean (piWeight (fun j => uniformWeight (V j)))
        (fun x => g (fun i => label i (x (e i)))) = average g := by
  rw [mean_pi_uniform_eq_average]
  exact average_reindex_equiv e label g

omit [Fintype J] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  [Fintype A] [∀ i, Fintype (W i)] in
/-- Uniform expectation of an indicator is the actual finite fraction. -/
theorem average_indicator {P : Type w} [Fintype P] (B : Finset P) :
    average (indicator B) = ProfileMass.fraction B := by
  simp [average, indicator, ProfileMass.fraction, Finset.sum_ite_mem]

/-- A local bad-profile fraction is the global probability of seeing it
under independently and uniformly chosen labels. -/
theorem mean_uniform_reindex_bad (e : A ↪ J) (label : ∀ i, V (e i) ≃ W i)
    (B : Finset (∀ i, W i)) :
    mean (piWeight (fun j => uniformWeight (V j)))
        (fun x => indicator B (fun i => label i (x (e i)))) =
      ProfileMass.fraction B :=
  (mean_uniform_reindex_equiv e label (indicator B)).trans (average_indicator B)

omit [Fintype A] [∀ i, Fintype (W i)] in
theorem mean_uniform_restrict_bad (S : Finset J) (B : Finset (LocalVertices V S)) :
    mean (piWeight (fun j => uniformWeight (V j)))
        (fun x => indicator B (LocalVertices.globalRestrict x S)) =
      ProfileMass.fraction B := by
  rw [mean_pi_uniform_eq_average, average_restrict, average_indicator]

end SingletonTransfer.Regularity.ProfileSampling
