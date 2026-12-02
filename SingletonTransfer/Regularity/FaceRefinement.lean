module

public import SingletonTransfer.Regularity.FacePartition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Operations

/-!
# Refining face partitions by actual witness sets

On each face, keep the old label together with the membership bits of the
specified witness sets. Only attained combinations become new labels. Thus
every refined face cell is nonempty and its number of labels is bounded by
the old count times `2^q`. A union of `q` intersections of these face tests
is measurable in the refined polyad profile.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}

/-- A finer face partition remembers every old face label. -/
def Refines (Q P : FacePartition k I V) : Prop :=
  ∀ X, (P.label X).FactorsThrough (Q.label X)

theorem Refines.refl (P : FacePartition k I V) : P.Refines P :=
  fun _ _ _ h => h

theorem Refines.trans {P Q R : FacePartition k I V}
    (hRQ : R.Refines Q) (hQP : Q.Refines P) : R.Refines P :=
  fun X _ _ h => hQP X (hRQ X h)

/-- Refinement on shared faces induces refinement on every polyad profile. -/
theorem Refines.profile_factors {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) :
    (P.profile e).FactorsThrough (Q.profile e) := by
  intro a b h
  funext i
  exact hQP (KGraph.faceTuple e.val e.property i) (congrFun h i)

variable (P : FacePartition k I V)

/-- An old face label augmented by its actual witness membership bits. -/
def splitLabel
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) (a : LocalVertices V X.val) :
    Fin (P.size X) × (Fin q → Bool) :=
  (P.label X a, fun j => decide (a ∈ S X j))

variable [∀ i, Fintype (V i)]

/-- The refinement uses exactly the attained old-label/membership patterns. -/
def refineWitnesses
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val)) :
    FacePartition k I V where
  size := fun X => Fintype.card (Set.range (P.splitLabel S X))
  size_pos := by
    intro X
    obtain ⟨a, _⟩ := P.label_surjective X ⟨0, P.size_pos X⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨P.splitLabel S X a, ⟨a, rfl⟩⟩⟩
  label := fun X => Fintype.equivFin (Set.range (P.splitLabel S X)) ∘
    Set.rangeFactorization (P.splitLabel S X)
  label_surjective := fun _ => (Fintype.equivFin _).surjective.comp
    Set.rangeFactorization_surjective

/-- At most one binary choice is added for each supplied face test. -/
theorem refineWitnesses_size_le
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) :
    (P.refineWitnesses S).size X ≤ P.size X * 2 ^ q := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : Set.range (P.splitLabel S X) → Fin (P.size X) × (Fin q → Bool))
    Subtype.val_injective
  simpa only [refineWitnesses, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] using h

/-- Remembering the old label keeps every old nonempty face cell distinct. -/
theorem size_le_refineWitnesses
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) : P.size X ≤ (P.refineWitnesses S).size X := by
  let π : Set.range (P.splitLabel S X) → Fin (P.size X) := fun c => c.val.1
  have hπ : Function.Surjective π := by
    intro c
    obtain ⟨a, ha⟩ := P.label_surjective X c
    exact ⟨⟨P.splitLabel S X a, ⟨a, rfl⟩⟩, ha⟩
  simpa only [refineWitnesses, Fintype.card_fin] using
    Fintype.card_le_of_surjective π hπ

/-- Adding no witness tests leaves the exact number of face cells unchanged. -/
theorem refineWitnesses_zero_size
    (S : ∀ X : Face (k - 1) I, Fin 0 → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) : (P.refineWitnesses S).size X = P.size X := by
  apply Nat.le_antisymm
  · simpa using P.refineWitnesses_size_le S X
  · exact P.size_le_refineWitnesses S X

/-- The compression identifies exactly equal augmented labels. -/
theorem refineWitnesses_label_eq_iff
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) (a b : LocalVertices V X.val) :
    (P.refineWitnesses S).label X a = (P.refineWitnesses S).label X b ↔
      P.splitLabel S X a = P.splitLabel S X b := by
  change (Fintype.equivFin _) (Set.rangeFactorization _ a) =
    (Fintype.equivFin _) (Set.rangeFactorization _ b) ↔ _
  rw [(Fintype.equivFin _).injective.eq_iff, Subtype.ext_iff]
  rfl

theorem refineWitnesses_refines
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val)) :
    (P.refineWitnesses S).Refines P := by
  intro X a b h
  exact congrArg Prod.fst ((P.refineWitnesses_label_eq_iff S X a b).mp h)

theorem profile_refines
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) :
    (P.profile e).FactorsThrough ((P.refineWitnesses S).profile e) :=
  (P.refineWitnesses_refines S).profile_factors e

/-- The new label determines membership in every supplied face test. -/
theorem witness_membership_factors
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) (j : Fin q) :
    (fun a : LocalVertices V X.val => decide (a ∈ S X j)).FactorsThrough
      ((P.refineWitnesses S).label X) := by
  intro a b h
  exact congrFun (congrArg Prod.snd
    ((P.refineWitnesses_label_eq_iff S X a b).mp h)) j

omit P in
/-- A union of actual face intersections on one constituent. -/
def witnessUnion
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) : Finset (LocalVertices V e.val) :=
  Finset.univ.filter fun a => ∃ j : Fin q, ∀ i : Fin k,
    LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) a ∈
      S (KGraph.faceTuple e.val e.property i) j

omit P in
@[simp] theorem mem_witnessUnion
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) (a : LocalVertices V e.val) :
    a ∈ witnessUnion S e ↔ ∃ j : Fin q, ∀ i : Fin k,
      LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property i) a ∈
        S (KGraph.faceTuple e.val e.property i) j := by
  simp only [witnessUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Equal refined polyad profiles have equal membership in the entire union. -/
theorem witnessUnion_membership_factors
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) :
    (fun a => decide (a ∈ witnessUnion S e)).FactorsThrough
      ((P.refineWitnesses S).profile e) := by
  intro a b h
  apply decide_eq_decide.mpr
  simp only [mem_witnessUnion]
  apply exists_congr
  intro j
  apply forall_congr'
  intro i
  exact decide_eq_decide.mp
    (P.witness_membership_factors S (KGraph.faceTuple e.val e.property i) j
      (congrFun h i))

/-- A refinement containing all witness bits also measures any indexed
subfamily, allowing witnesses from different old cells to be concatenated. -/
theorem witnessUnion_reindex_membership_factors
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    {r : ℕ} (σ : Fin r → Fin q) (e : Face k I) :
    (fun a => decide (a ∈ witnessUnion (fun X j => S X (σ j)) e)).FactorsThrough
      ((P.refineWitnesses S).profile e) := by
  intro a b h
  apply decide_eq_decide.mpr
  simp only [mem_witnessUnion]
  apply exists_congr
  intro j
  apply forall_congr'
  intro i
  exact decide_eq_decide.mp
    (P.witness_membership_factors S (KGraph.faceTuple e.val e.property i) (σ j)
      (congrFun h i))

end SingletonTransfer.Regularity.FacePartition
