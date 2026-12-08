module

public import SingletonTransfer.Structure.InducedProfileRestriction

/-! # Disjoint vertex sets give independent induced observations -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open KGraph Palette WeightedKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w z
variable {k N : ℕ} {U : Type u} {V : Type v} {Z : Type w} {X : Type z}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype Z] [DecidableEq Z] [Fintype X]

omit [Fintype Z] [DecidableEq Z] in
theorem mean_sum_blocks (w : X → ℝ) (F : (U → X) → ℝ) (G : (V → X) → ℝ) :
    mean (piWeight (fun _ : U ⊕ V => w))
        (fun x => F (x ∘ Sum.inl) * G (x ∘ Sum.inr)) =
      mean (piWeight (fun _ : U => w)) F * mean (piWeight (fun _ : V => w)) G := by
  have he : mean (piWeight (fun _ : U ⊕ V => w))
        (fun x => F (x ∘ Sum.inl) * G (x ∘ Sum.inr)) =
      ∑ p : (U → X) × (V → X),
        (piWeight (fun _ : U => w) p.1 * F p.1) *
          (piWeight (fun _ : V => w) p.2 * G p.2) := by
    apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow U V X)
    intro x
    change piWeight (fun _ : U ⊕ V => w) x *
      (F (x ∘ Sum.inl) * G (x ∘ Sum.inr)) =
      (piWeight (fun _ : U => w) (x ∘ Sum.inl) * F (x ∘ Sum.inl)) *
        (piWeight (fun _ : V => w) (x ∘ Sum.inr) * G (x ∘ Sum.inr))
    unfold piWeight
    rw [Fintype.prod_sum_type]
    dsimp only [Function.comp_def]
    ring
  rw [he, Fintype.sum_prod_type]
  unfold mean
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

omit [Fintype X] in
/-- These are genuine moments of the whole induced graphs on disjoint
vertex sets, including nonedge conditions and arbitrary real tests. -/
theorem expectation_disjoint {p : HomProfile k} (hp : p ∈ limitProfiles k)
    (f : U ↪ Z) (g : V ↪ Z) (hdisj : ∀ u v, f u ≠ g v)
    (F : Finset (Edge k U) → ℝ) (G : Finset (Edge k V) → ℝ) :
    expectation p (fun A => F (restrict f A) * G (restrict g A)) =
      expectation p F * expectation p G := by
  have hc : IsClosed {p : HomProfile k |
      expectation p (fun A => F (restrict f A) * G (restrict g A)) =
        expectation p F * expectation p G} :=
    isClosed_eq (continuous_expectation _) ((continuous_expectation F).mul (continuous_expectation G))
  apply closure_minimal (t := {p : HomProfile k |
    expectation p (fun A => F (restrict f A) * G (restrict g A)) =
      expectation p F * expectation p G}) ?_ hc hp
  rintro p ⟨N, hN, B, rfl⟩
  change expectation (finiteHomProfile B hN) (fun A => F (restrict f A) * G (restrict g A)) =
    expectation (finiteHomProfile B hN) F * expectation (finiteHomProfile B hN) G
  rw [expectation_finite B hN, expectation_finite B hN, expectation_finite B hN]
  simp_rw [restrict_observation]
  let e : U ⊕ V ↪ Z := ⟨Sum.elim f g, by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (f.injective h)
      | inr b => exact (hdisj a b h).elim
    | inr a =>
      cases b with
      | inl b => exact (hdisj b a h.symm).elim
      | inr b => exact congrArg Sum.inr (g.injective h)⟩
  calc
    _ = mean (piWeight (fun _ : U ⊕ V => uniformFinWeight N))
      (fun x => F (observation B (x ∘ Sum.inl)) * G (observation B (x ∘ Sum.inr))) :=
      mean_restrict_injective (fun _ : Z => uniformFinWeight N)
        (fun _ => isProbabilityWeight_uniformFinWeight hN) e e.injective
        (fun x => F (observation B (x ∘ Sum.inl)) * G (observation B (x ∘ Sum.inr)))
    _ = _ := mean_sum_blocks (uniformFinWeight N) (fun x => F (observation B x))
      (fun x => G (observation B x))

end SingletonTransfer.Structure.InducedProfile
