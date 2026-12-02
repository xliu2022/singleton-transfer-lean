module

public import SingletonTransfer.Regularity.FaceRefinementFamily
public import SingletonTransfer.Regularity.PartiteTests

/-!
# Clique-union tests measured by shared-face refinements

For positive uniformity, the canonical vertex-deletion faces enumerate all
codimension-one subsets of an index edge. Thus the geometric witnesses used
for refinement are precisely the local clique-union tests, and their images
are the actual unordered crossing clique-union tests.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- The canonical face-test union is the full local clique union. The
positive-uniformity condition is needed for the deletion enumeration. -/
theorem witnessUnion_eq_cliqueUnion (hk : 0 < k)
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) :
    witnessUnion S e = LocalVertices.cliqueUnion (fun j X => S X j) e.val := by
  ext a
  simp only [mem_witnessUnion, LocalVertices.mem_cliqueUnion]
  apply exists_congr
  intro j
  rw [LocalVertices.mem_cliqueDomain]
  constructor
  · intro h X hX
    obtain ⟨i, rfl⟩ := KGraph.faceTuple_surjective e.val e.property hk X hX
    exact h i
  · intro h i
    exact h (KGraph.faceTuple e.val e.property i)
      (KGraph.faceTuple_subset e.val e.property i)

/-- Images of the actual refinement witnesses are unordered crossing
clique unions of actual lower graphs. -/
theorem image_witnessUnion [Fintype I] (hk : 0 < k)
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) :
    (witnessUnion S e).image LocalVertices.toEdge =
      crossingCliqueUnion (fun j => partiteGraph (fun X => S X j)) e.val := by
  rw [witnessUnion_eq_cliqueUnion hk]
  exact image_localCliqueUnion _ _

/-- Witness subrelations give exactly permitted local clique-union tests. -/
theorem witnessUnion_isCliqueUnion (hk : 0 < k)
    (A : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val))
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (hS : ∀ X j, S X j ⊆ A X) (e : Face k I) :
    LocalVertices.IsCliqueUnion A e.val q (witnessUnion S e) :=
  ⟨fun j X => S X j, fun j X => hS X j, (witnessUnion_eq_cliqueUnion hk S e).symm⟩

/-- Every actual local clique-union test can be measured by a genuine
shared-face refinement, with the explicit binary label bound. -/
theorem exists_refinement_for_cliqueUnion (P : FacePartition k I V) (hk : 0 < k)
    {A : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val)}
    {e : Face k I} {B : Finset (LocalVertices V e.val)}
    (hB : LocalVertices.IsCliqueUnion A e.val q B) :
    ∃ Q : FacePartition k I V,
      Q.Refines P ∧ (∀ X, Q.size X ≤ P.size X * 2 ^ q) ∧
        (indicator B).FactorsThrough (Q.profile e) := by
  obtain ⟨T, _, rfl⟩ := hB
  let S := fun X j => T j X
  refine ⟨P.refineWitnesses S, P.refineWitnesses_refines S,
    P.refineWitnesses_size_le S, ?_⟩
  have heq := witnessUnion_eq_cliqueUnion hk S e
  rw [← heq]
  exact P.witnessUnion_indicator_factors_profile S e

end SingletonTransfer.Regularity.FacePartition
