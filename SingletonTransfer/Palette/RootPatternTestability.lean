module

public import SingletonTransfer.Palette.RootPatternCounts
public import SingletonTransfer.Constructions.WeightedMixedCSPTestability

/-!
# Local root labellings give a global labelling with few invalid images

Every actual injective bounded colour tuple contributes the forbidden labels
of its full induced palette. Mixed-arity testability provides one assignment
for all these actual constraints, and its weighted error is exactly the total
probability of injective invalid labelled images.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open FiniteCSP WeightedKernel
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}
  {q H : ℕ}

/-- A fixed finite code includes the data label and every distinguished root. -/
def rootLabelCode (q : ℕ) : Option (Fin q) ≃ Fin (q+1) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Every small induced colour set admits an actual valid common root labelling. -/
def LocallyRootLabelled (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (q M : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ M →
    ∃ ρ : S → Option (Fin q), ValidRootLabelling A (Q.induce S) ρ

/-- All invalid labels of all actual induced bounded colour tuples. -/
def rootPatternSystem (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (q H : ℕ) : MixedSystem H V (Fin (q+1)) := fun _r =>
  { relations := fun ℓ => Finset.univ.filter fun x =>
      Function.Injective x ∧
        ¬ ValidRootLabelling A (Q.clone x) ((rootLabelCode q).symm ∘ ℓ)
    injective := fun _ _ hx => (Finset.mem_filter.mp hx).2.1 }

@[simp] theorem mem_rootPatternSystem (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (r : Fin (H+1)) (ℓ : Fin r.val → Fin (q+1)) (x : Fin r.val → V) :
    x ∈ (rootPatternSystem A Q q H r).relations ℓ ↔
      Function.Injective x ∧
        ¬ ValidRootLabelling A (Q.clone x) ((rootLabelCode q).symm ∘ ℓ) := by
  simp only [rootPatternSystem, Finset.mem_filter, Finset.mem_univ, true_and]

theorem LocallyRootLabelled.locallySatisfiable
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} {M : ℕ}
    (hQ : LocallyRootLabelled A Q q M) :
    (rootPatternSystem A Q q H).LocallySatisfiable M := by
  intro S hS
  obtain ⟨ρ, hρ⟩ := hQ S hS
  let labels : V → Option (Fin q) := fun v => if hv : v ∈ S then ρ ⟨v, hv⟩ else none
  let σ : V → Fin (q+1) := rootLabelCode q ∘ labels
  refine ⟨σ, ?_⟩
  intro r ℓ x hx hxs
  by_contra hnone
  push Not at hnone
  have hbad := ((mem_rootPatternSystem A Q r ℓ x).mp hx).2
  let f : Hom (Q.clone x) (Q.induce S) :=
    { toFun := fun i => ⟨x i, hxs i⟩
      map_tuple := fun t ht => mem_induce.mpr
        ((Palette.mem_clone (P := Q) (f := x) (t := t)).mp ht) }
  apply hbad
  apply hρ.pullback f
  intro i
  have hi := congrArg (rootLabelCode q).symm (hnone i)
  simpa only [σ, labels, Function.comp_apply, dite_eq_left (hxs i), Equiv.symm_apply_apply]
    using hi

/-- The actual violated clauses are the disjoint label fibres of invalid images. -/
theorem rootPatternSystem_violated (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (σ : V → Fin (q+1)) (r : Fin (H+1)) (ℓ : Fin r.val → Fin (q+1)) :
    (rootPatternSystem A Q q H r).violated σ ℓ =
      (rootInvalidTuples A Q ((rootLabelCode q).symm ∘ σ) r.val).filter
        (fun x => σ ∘ x = ℓ) := by
  ext x
  simp only [System.mem_violated, mem_rootPatternSystem,
    Finset.mem_filter, mem_rootInvalidTuples]
  constructor
  · rintro ⟨⟨hx, hbad⟩, hℓ⟩
    have he : σ ∘ x = ℓ := funext hℓ
    refine ⟨⟨hx, ?_⟩, he⟩
    simpa only [Function.comp_assoc, he] using hbad
  · rintro ⟨⟨hx, hbad⟩, he⟩
    refine ⟨⟨hx, ?_⟩, fun i => congrFun he i⟩
    simpa only [Function.comp_assoc, he] using hbad

/-- There is no loss between actual weighted constraint violations and
the bounded injective invalid-image probability. -/
theorem rootPatternSystem_weightedViolations
    (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (σ : V → Fin (q+1)) (μ : V → ℝ) :
    (rootPatternSystem A Q q H).weightedViolations μ σ =
      rootInvalidMass A Q ((rootLabelCode q).symm ∘ σ) μ H := by
  unfold MixedSystem.weightedViolations rootInvalidMass
  apply Finset.sum_congr rfl
  intro r _
  simp only [System.weightedViolations, rootPatternSystem_violated, mass]
  exact Finset.sum_fiberwise _ (fun x => σ ∘ x) _

/-- The local cutoff precedes the number of colours and their arbitrary real
weights; one actual root labelling has small total invalid-image probability. -/
theorem exists_rootPattern_testability_bound
    (A : ∀ i, Palette 3 (W i)) (q H : ℕ) (hH : 0 < H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, ∀ μ : Fin m → ℝ,
      IsProbabilityWeight μ → ∀ Q : Palette 3 (Fin m),
      LocallyRootLabelled A Q q M →
        ∃ ρ : Fin m → Option (Fin q), rootInvalidMass A Q ρ μ H ≤ ε := by
  obtain ⟨M, hM, htest⟩ :=
    exists_weighted_mixed_local_satisfiability_bound H (q+1) hH (Nat.succ_pos _) hε
  refine ⟨M, hM, ?_⟩
  intro m μ hμ Q hQ
  obtain ⟨σ, hσ⟩ := htest m μ hμ (rootPatternSystem A Q q H)
    hQ.locallySatisfiable
  exact ⟨(rootLabelCode q).symm ∘ σ,
    (rootPatternSystem_weightedViolations A Q σ μ).symm.trans_le hσ⟩

end SingletonTransfer.Palette
