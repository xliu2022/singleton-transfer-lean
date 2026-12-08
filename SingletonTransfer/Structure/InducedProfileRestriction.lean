module

public import SingletonTransfer.Structure.InducedProfileFinite
public import SingletonTransfer.Weighted.IndependentMarginals

/-! # Exact restriction consistency of the induced finite laws -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open KGraph Palette WeightedKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w
variable {k N : ℕ} {U : Type u} {V : Type v} {Z : Type w}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype Z] [DecidableEq Z]

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq Z] in
def edgeMap (f : U ↪ V) : Edge k U ↪ Edge k V where
  toFun e := ⟨e.val.image f, by
    rw [Finset.card_image_of_injective _ f.injective]
    exact e.property⟩
  inj' := by
    intro e e' h
    apply Subtype.ext
    exact Finset.image_injective f.injective (congrArg Subtype.val h)

omit [Fintype U] [DecidableEq U] [Fintype V] [Fintype Z] [DecidableEq Z] in
@[simp] theorem edgeMap_val (f : U ↪ V) (e : Edge k U) :
    (edgeMap f e).val = e.val.image f := rfl

omit [Fintype Z] [DecidableEq Z] in
def restrict (f : U ↪ V) (A : Finset (Edge k V)) : Finset (Edge k U) :=
  Finset.univ.filter (fun e => edgeMap f e ∈ A)

omit [DecidableEq U] [Fintype V] [Fintype Z] [DecidableEq Z] in
@[simp] theorem mem_restrict (f : U ↪ V) (A : Finset (Edge k V)) (e : Edge k U) :
    e ∈ restrict f A ↔ edgeMap f e ∈ A := by
  simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype Z] [DecidableEq Z] in
theorem restrict_observation (f : U ↪ V) (G : KGraph k (Fin N)) (x : V → Fin N) :
    restrict f (observation G x) = observation G (x ∘ f) := by
  ext e
  rw [mem_restrict, mem_observation, mem_observation, edgeMap_val, Finset.image_image]

omit [DecidableEq U] [Fintype Z] in
theorem restrict_comp (f : U ↪ V) (g : V ↪ Z) (A : Finset (Edge k Z)) :
    restrict f (restrict g A) = restrict (f.trans g) A := by
  ext e
  simp only [mem_restrict]
  have he : edgeMap g (edgeMap f e) = edgeMap (f.trans g) e := by
    apply Subtype.ext
    simp only [edgeMap_val, Finset.image_image]
    rfl
  rw [he]

omit [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z] in
theorem restrict_refl (A : Finset (Edge k V)) : restrict (Function.Embedding.refl V) A = A := by
  ext e
  rw [mem_restrict]
  have he : edgeMap (Function.Embedding.refl V) e = e := by
    apply Subtype.ext
    rw [edgeMap_val]
    exact Finset.image_id
  rw [he]

omit [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z] in
def expectation (p : HomProfile k) (F : Finset (Edge k V) → ℝ) : ℝ :=
  mean (mass p) F

omit [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z] in
theorem continuous_expectation (F : Finset (Edge k V) → ℝ) :
    Continuous (fun p : HomProfile k => expectation p F) := by
  unfold expectation mean
  exact continuous_finsetSum _ (fun A _ => (continuous_mass A).mul continuous_const)

omit [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z] in
theorem expectation_finite (G : KGraph k (Fin N)) (hN : 0 < N)
    (F : Finset (Edge k V) → ℝ) :
    expectation (finiteHomProfile G hN) F =
      mean (piWeight (fun _ : V => uniformFinWeight N)) (fun x => F (observation G x)) := by
  change (∑ A, mass (finiteHomProfile G hN) A * F A) = _
  simp_rw [mass_finite G hN, ← mean_mul_const]
  rw [← mean_sum]
  unfold mean
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  simp

omit [Fintype Z] [DecidableEq Z] in
/-- Every actual induced distribution restricts to the law on the chosen
vertices. The statement holds for all finite real tests, hence for all events. -/
theorem expectation_restrict {p : HomProfile k} (hp : p ∈ limitProfiles k)
    (f : U ↪ V) (F : Finset (Edge k U) → ℝ) :
    expectation p (fun A => F (restrict f A)) = expectation p F := by
  have hc : IsClosed {p : HomProfile k |
      expectation p (fun A => F (restrict f A)) = expectation p F} :=
    isClosed_eq (continuous_expectation _) (continuous_expectation _)
  apply closure_minimal (t := {p : HomProfile k |
    expectation p (fun A => F (restrict f A)) = expectation p F}) ?_ hc hp
  rintro p ⟨N, hN, G, rfl⟩
  change expectation (finiteHomProfile G hN) (fun A => F (restrict f A)) =
    expectation (finiteHomProfile G hN) F
  rw [expectation_finite G hN, expectation_finite G hN]
  simp_rw [restrict_observation]
  exact mean_restrict_injective (fun _ : V => uniformFinWeight N)
    (fun _ => isProbabilityWeight_uniformFinWeight hN) f f.injective
    (fun x => F (observation G x))

end SingletonTransfer.Structure.InducedProfile
