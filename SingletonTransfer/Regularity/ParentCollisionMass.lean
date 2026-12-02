module

public import SingletonTransfer.Regularity.ParentCrossingFaces
public import SingletonTransfer.Regularity.PartiteClique
public import SingletonTransfer.Palette.SharpCollision

/-!
# Actual assignment mass of parent collisions

The probability weight on a parent is its number of retained actual vertices
divided by the total retained number. The birthday bound therefore controls
actual vertex tuples, even when child classes have different sizes. Unordered
fine-face assignments are counted through their genuine partite hypergraph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

namespace VertexRefinement

variable {I : Type u} {J : Type v} {W : J → Type w}
  [Fintype J] [∀ j, Fintype (W j)]

/-- Ordered tuples of actual refined vertices that repeat a parent type. -/
def parentCollisionTuples (τ : J → I) (k : ℕ) : Finset (Fin k → Sigma W) :=
  Finset.univ.filter fun t => ¬ Function.Injective (fun a => τ (t a).1)

@[simp] theorem mem_parentCollisionTuples (τ : J → I) (k : ℕ) (t : Fin k → Sigma W) :
    t ∈ parentCollisionTuples (W := W) τ k ↔
      ¬ Function.Injective (fun a => τ (t a).1) := by
  simp only [parentCollisionTuples, Finset.mem_filter, Finset.mem_univ, true_and]

theorem parentCollisionTuples_eq_empty_of_card_eq_zero (τ : J → I) (k : ℕ)
    (hN : Fintype.card (Sigma W) = 0) : parentCollisionTuples (W := W) τ k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨i, j, _, _⟩ := Function.not_injective_iff.mp (mem_parentCollisionTuples τ k t |>.mp ht)
  have hpos : 0 < Fintype.card (Sigma W) := Fintype.card_pos_iff.mpr ⟨t i⟩
  omega

theorem parentCollisionTuples_eq_empty_of_rank_le_one (τ : J → I) (k : ℕ)
    (hk : k ≤ 1) : parentCollisionTuples (W := W) τ k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨i, j, _, hij⟩ := Function.not_injective_iff.mp (mem_parentCollisionTuples τ k t |>.mp ht)
  apply hij
  apply Fin.ext
  omega

section FiniteParents

variable [Fintype I]

/-- Uniform actual vertices induce the correct, possibly nonuniform, parent
weights. Their largest fibre bounds the normalized collision count. -/
theorem normalized_card_parentCollisionTuples_le (τ : J → I) (k : ℕ)
    (hN : 0 < Fintype.card (Sigma W)) {M : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ i, ((parentVertices (W := W) τ i).card : ℝ) ≤ M) :
    ((parentCollisionTuples (W := W) τ k).card : ℝ) /
        (Fintype.card (Sigma W) : ℝ) ^ k ≤
      (k.choose 2 : ℝ) * (M / Fintype.card (Sigma W)) := by
  classical
  let N : ℝ := Fintype.card (Sigma W)
  let μ : Sigma W → ℝ := fun _ => N⁻¹
  let p : Sigma W → I := fun x => τ x.1
  let w := Palette.pushWeight p μ
  have hNpos : 0 < N := Nat.cast_pos.mpr hN
  have hμ : Palette.IsProbabilityWeight μ := by
    constructor
    · intro x
      exact inv_nonneg.mpr (le_of_lt hNpos)
    · simp only [μ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hNpos)
  have hw (i : I) : w i = ((parentVertices (W := W) τ i).card : ℝ) / N := by
    simp only [w, Palette.pushWeight, μ, p, parentVertices, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv]
  let Q : Palette k I := ⟨Finset.univ.filter fun t => ¬ Function.Injective t⟩
  have hcollision : Palette.weightedValue Q w =
      Palette.collisionMass (k := k) Set.univ w := by
    simp only [Palette.weightedValue, Q, Finset.sum_filter, Palette.collisionMass]
    apply Finset.sum_congr rfl
    intro t _
    have hevent : (∃ i j, i ≠ j ∧ t i = t j ∧ t i ∈ (Set.univ : Set I)) ↔
        ¬ Function.Injective t := by
      rw [Function.not_injective_iff]
      constructor
      · rintro ⟨i, j, hij, he, _⟩
        exact ⟨i, j, he, hij⟩
      · rintro ⟨i, j, he, hij⟩
        exact ⟨i, j, hij, he, Set.mem_univ _⟩
    simp only [hevent]
  have hactual : Palette.weightedValue Q w =
      ((parentCollisionTuples (W := W) τ k).card : ℝ) / N ^ k := by
    rw [Palette.weightedValue_pushWeight]
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, μ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_filter]
    simp only [parentCollisionTuples, p, Function.comp_def, Finset.sum_const,
      nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  rw [← hactual, hcollision]
  exact Palette.collisionMass_le_choose Set.univ (hμ.pushWeight p)
    (div_nonneg hM (le_of_lt hNpos)) (fun i _ => by
      change w i ≤ M / N
      rw [hw]
      exact div_le_div_of_nonneg_right (hmax i) (le_of_lt hNpos))

/-- The same bound as an actual finite tuple count, including an empty union. -/
theorem card_parentCollisionTuples_le (τ : J → I) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ i, ((parentVertices (W := W) τ i).card : ℝ) ≤ M) :
    ((parentCollisionTuples (W := W) τ k).card : ℝ) ≤
      (k.choose 2 : ℝ) * (M / Fintype.card (Sigma W)) *
        (Fintype.card (Sigma W) : ℝ) ^ k := by
  by_cases hN : Fintype.card (Sigma W) = 0
  · rw [parentCollisionTuples_eq_empty_of_card_eq_zero τ k hN]
    simp [hN]
  · have hNpos : 0 < Fintype.card (Sigma W) := Nat.pos_of_ne_zero hN
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hNpos) k)).mp
      (normalized_card_parentCollisionTuples_le τ k hNpos hM hmax)

end FiniteParents

/-- The actual fine faces on which two different child classes share a parent. -/
def parentCollisionFaces (τ : J → I) (k : ℕ) : Finset (Face k J) :=
  Finset.univ.filter fun X => ¬ ParentCrossing τ X.val

@[simp] theorem mem_parentCollisionFaces (τ : J → I) (k : ℕ) (X : Face k J) :
    X ∈ parentCollisionFaces τ k ↔ ¬ ParentCrossing τ X.val := by
  simp only [parentCollisionFaces, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Total actual assignment volume over the parent-colliding fine faces. -/
def parentCollisionAssignmentMass (τ : J → I) (k : ℕ) : ℕ :=
  ∑ X ∈ parentCollisionFaces τ k, Fintype.card (LocalVertices W X.val)

theorem parentCollisionAssignmentMass_eq_sum_prod (τ : J → I) (k : ℕ) :
    parentCollisionAssignmentMass (W := W) τ k =
      ∑ X ∈ parentCollisionFaces τ k, ∏ j ∈ X.val, Fintype.card (W j) := by
  apply Finset.sum_congr rfl
  intro X _
  rw [Fintype.card_pi]
  exact Finset.prod_coe_sort X.val (fun j => Fintype.card (W j))

/-- Each actual assignment in a face relation represents one distinct
unordered edge, including its uniquely determined fine-class support. -/
def assignmentEdgeEquiv {k : ℕ}
    (S : ∀ X : Face k J, Finset (LocalVertices W X.val)) :
    (Σ X : Face k J, ↥(S X)) ≃ (partiteGraph S).edges :=
  Equiv.ofBijective
    (fun x => ⟨LocalVertices.toEdge x.2.val,
      (toEdge_mem_partiteGraph S x.1 x.2.val).mpr x.2.property⟩)
    ⟨by
      rintro ⟨X, a⟩ ⟨Y, b⟩ hab
      have he := congrArg Subtype.val hab
      have hXY : X = Y := by
        apply Subtype.ext
        have hs := congrArg clusterSupport he
        simpa only [LocalVertices.support_toEdge] using hs
      subst Y
      have hab' : a = b := Subtype.ext (LocalVertices.toEdge_injective he)
      subst b
      rfl,
    by
      rintro ⟨E, hE⟩
      obtain ⟨X, a, ha, rfl⟩ := (mem_partiteGraph S E).mp hE
      exact ⟨⟨X, ⟨a, ha⟩⟩, rfl⟩⟩

theorem card_partiteGraph_eq_sum {k : ℕ}
    (S : ∀ X : Face k J, Finset (LocalVertices W X.val)) :
    (partiteGraph S).edges.card = ∑ X, (S X).card := by
  calc
    _ = Fintype.card (Σ X : Face k J, ↥(S X)) :=
      (Fintype.card_coe _).symm.trans (Fintype.card_congr (assignmentEdgeEquiv S).symm)
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_coe]

/-- All actual fine-crossing assignments whose face repeats a parent type. -/
def parentCollisionGraph (τ : J → I) (k : ℕ) : KGraph k (Sigma W) :=
  partiteGraph fun X => if ParentCrossing τ X.val then ∅ else Finset.univ

/-- The bad-face volume sum is the actual number of edges of this graph. -/
theorem card_parentCollisionGraph (τ : J → I) (k : ℕ) :
    (parentCollisionGraph (W := W) τ k).edges.card =
      parentCollisionAssignmentMass (W := W) τ k := by
  rw [parentCollisionGraph, card_partiteGraph_eq_sum]
  simp only [parentCollisionAssignmentMass, parentCollisionFaces, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hX : ParentCrossing τ X.val <;> simp [hX]

/-- Every ordering of an actual parent-colliding fine edge is a parent-colliding
tuple. Vertices themselves need not repeat. -/
theorem parentCollisionGraph_tuples_subset (τ : J → I) (k : ℕ) :
    (parentCollisionGraph (W := W) τ k).toPalette.tuples ⊆
      parentCollisionTuples (W := W) τ k := by
  intro t ht
  rw [KGraph.mem_toPalette] at ht
  obtain ⟨X, a, ha, he⟩ := (mem_partiteGraph _ _).mp ht
  have hX : ¬ ParentCrossing τ X.val := by
    by_contra h
    simp only [ite_eq_left h, Finset.notMem_empty] at ha
  rw [mem_parentCollisionTuples]
  intro hinj
  apply hX
  intro i hi j hj hij
  have hmemi : (⟨i, a ⟨i, hi⟩⟩ : Sigma W) ∈ KGraph.tupleEdge t :=
    he ▸ LocalVertices.mem_toEdge_self a ⟨i, hi⟩
  have hmemj : (⟨j, a ⟨j, hj⟩⟩ : Sigma W) ∈ KGraph.tupleEdge t :=
    he ▸ LocalVertices.mem_toEdge_self a ⟨j, hj⟩
  obtain ⟨p, hp⟩ := KGraph.mem_tupleEdge.mp hmemi
  obtain ⟨q, hq⟩ := KGraph.mem_tupleEdge.mp hmemj
  have hpq : p = q := hinj (by simpa only [hp, hq] using hij)
  have heq : (⟨i, a ⟨i, hi⟩⟩ : Sigma W) = ⟨j, a ⟨j, hj⟩⟩ :=
    hp.symm.trans ((congrArg t hpq).trans hq)
  exact congrArg Sigma.fst heq

/-- The factorial is exact: every unordered fine-face assignment has all its
distinct orderings among the actual bad tuples. -/
theorem factorial_mul_parentCollisionAssignmentMass_le (τ : J → I) (k : ℕ) :
    k.factorial * parentCollisionAssignmentMass (W := W) τ k ≤
      (parentCollisionTuples (W := W) τ k).card := by
  rw [← card_parentCollisionGraph τ k, ← KGraph.card_toPalette]
  exact Finset.card_le_card (parentCollisionGraph_tuples_subset τ k)

/-- A bound on actual parent fibres controls the full sum of bad-face volumes. -/
theorem parentCollisionAssignmentMass_le [Fintype I] (τ : J → I) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ i, ((parentVertices (W := W) τ i).card : ℝ) ≤ M) :
    (k.factorial : ℝ) * parentCollisionAssignmentMass (W := W) τ k ≤
      (k.choose 2 : ℝ) * (M / Fintype.card (Sigma W)) *
        (Fintype.card (Sigma W) : ℝ) ^ k := by
  have hcard : ((k.factorial * parentCollisionAssignmentMass (W := W) τ k : ℕ) : ℝ) ≤
      ((parentCollisionTuples (W := W) τ k).card : ℝ) :=
    Nat.cast_le.mpr (factorial_mul_parentCollisionAssignmentMass_le τ k)
  simpa only [Nat.cast_mul] using hcard.trans (card_parentCollisionTuples_le τ k hM hmax)

/-- Equal actual child sizes turn the volume bound into an exact face count. -/
theorem parentCollisionAssignmentMass_eq_card_mul_pow (τ : J → I) (k m : ℕ)
    (hsize : ∀ j, Fintype.card (W j) = m) :
    parentCollisionAssignmentMass (W := W) τ k = (parentCollisionFaces τ k).card * m ^ k := by
  rw [parentCollisionAssignmentMass_eq_sum_prod]
  have hvol (X : Face k J) : (∏ j ∈ X.val, Fintype.card (W j)) = m ^ k := by
    simp only [hsize, Finset.prod_const, X.property]
  simp [hvol]

/-- Empty retained vertex unions have no bad-face assignments at any rank. -/
theorem parentCollisionAssignmentMass_eq_zero_of_card_eq_zero (τ : J → I) (k : ℕ)
    (hN : Fintype.card (Sigma W) = 0) : parentCollisionAssignmentMass (W := W) τ k = 0 := by
  have h := factorial_mul_parentCollisionAssignmentMass_le (W := W) τ k
  rw [parentCollisionTuples_eq_empty_of_card_eq_zero τ k hN, Finset.card_empty] at h
  exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)).resolve_left (Nat.factorial_ne_zero k)

/-- Rank zero and rank one cannot repeat a parent type. -/
theorem parentCollisionAssignmentMass_eq_zero_of_rank_le_one (τ : J → I) (k : ℕ)
    (hk : k ≤ 1) : parentCollisionAssignmentMass (W := W) τ k = 0 := by
  have h := factorial_mul_parentCollisionAssignmentMass_le (W := W) τ k
  rw [parentCollisionTuples_eq_empty_of_rank_le_one τ k hk, Finset.card_empty] at h
  exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)).resolve_left (Nat.factorial_ne_zero k)

/-- Jointly disjoint actual subclasses inherit the old parent-size budget.
Only the original classes, not the number of children, enter this bound. -/
theorem parentCollisionAssignmentMass_le_of_vertexEmbedding [Fintype I]
    {V : I → Type*} [∀ i, Fintype (V i)]
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M) (hmax : ∀ i, (Fintype.card (V i) : ℝ) ≤ M) :
    (k.factorial : ℝ) * parentCollisionAssignmentMass (W := W) τ k ≤
      (k.choose 2 : ℝ) * (M / Fintype.card (Sigma W)) *
        (Fintype.card (Sigma W) : ℝ) ^ k := by
  apply parentCollisionAssignmentMass_le τ k hM
  intro i
  exact (Nat.cast_le.mpr (card_parentVertices_le τ ι hι i)).trans (hmax i)

end VertexRefinement

end SingletonTransfer.Regularity
