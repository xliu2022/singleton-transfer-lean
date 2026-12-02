module

public import SingletonTransfer.Regularity.HierarchyFaceAbsorption

/-! Kernel checks for actual hierarchy encoding, refinement, and absorption. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase21EncodingChecks

open scoped BigOperators
open ComplexPartition PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {k t u : ℕ} {a : ℕ → ℕ}

example (P : Labeling V (k - 1) a) (X : Face (k - 1) I) :
    P.asFacePartition.size X ≤ ∏ j ∈ Finset.Icc 1 (k - 1),
      a j ^ (k - 1).choose j :=
  asFacePartition_size_le P X

example (P : Labeling V (2 - 1) a) (ha1 : a 1 = 1) (X : Face (2 - 1) I) :
    P.asFacePartition.size X = 1 := by
  have h := asFacePartition_size_le_from_two P ha1 X
  norm_num at h
  exact Nat.le_antisymm h (P.asFacePartition.size_pos X)

example (P : Labeling V (k - 1) a) (X : Face (k - 1) I)
    (x y : LocalVertices V X.val) :
    P.asFacePartition.label X x = P.asFacePartition.label X y ↔
      ofAssignment (P.restrict X.val) x = ofAssignment (P.restrict X.val) y :=
  asFacePartition_label_eq_iff P X x y

example (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (hQ : Q.Refines P.asFacePartition) (hk : 2 ≤ k)
    (e : Face k I) {x y : LocalVertices V e.val}
    (hxy : Q.profile e x = Q.profile e y) :
    ofAssignment (P.restrict e.val) x = ofAssignment (P.restrict e.val) y :=
  hQ.capturesHierarchy.profile_factors (by omega) e hxy

example (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.Refines P.asFacePartition) :
    (P.absorbFacePartition Q ht).Refines P :=
  absorbFacePartition_refines P Q ht hQ.capturesHierarchy

example (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t)
    (X : ↥(completeFaces (I := I) (k - 1))) (hX : X.val.card < k - 1)
    (x : LocalVertices V X.val) :
    ((P.absorbFacePartition Q ht).label X x).val = (P.label X x).val := by
  rw [label_absorbFacePartition_lower P Q ht X hX x]
  rfl

example (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.Refines P.asFacePartition) (hk : 2 ≤ k)
    (e : Face k I) (x : LocalVertices V e.val) :
    fiber ((P.absorbFacePartition Q ht).restrict e.val)
        (ofAssignment ((P.absorbFacePartition Q ht).restrict e.val) x) =
      Q.cell e (Q.profile e x) :=
  fiber_absorbFacePartition_eq_cell P Q ht hQ.capturesHierarchy hk e x

example (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.Refines P.asFacePartition) (hk : 2 ≤ k)
    (e : Face k I) (x : LocalVertices V e.val)
    (H : Finset (LocalVertices V e.val)) :
    (H ∩ fiber ((P.absorbFacePartition Q ht).restrict e.val)
      (ofAssignment ((P.absorbFacePartition Q ht).restrict e.val) x)).card =
      (H ∩ Q.cell e (Q.profile e x)).card := by
  rw [fiber_absorbFacePartition_eq_cell P Q ht hQ.capturesHierarchy hk e x]

example (P : Labeling V (k - 1) a) (Q R : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hu : ∀ X, R.size X ≤ u) (hRQ : R.Refines Q) :
    (P.absorbFacePartition R hu).Refines (P.absorbFacePartition Q ht) :=
  absorbFacePartition_refines_absorbFacePartition P Q R ht hu hRQ

example (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (X : Finset I) (hX : X.card < k - 1)
    (x : LocalVertices V X) :
    fiber ((P.absorbFacePartition Q ht).restrict X)
        (ofAssignment ((P.absorbFacePartition Q ht).restrict X) x) =
      fiber (P.restrict X) (ofAssignment (P.restrict X) x) :=
  fiber_absorbFacePartition_lower P Q ht X hX x

example (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.Refines P.asFacePartition) (hk : 2 ≤ k)
    (e : Face k I) (q : Q.Profile e) (hq : (Q.cell e q).Nonempty) :
    ∃ p : Profile e.val (k - 1) (absorbedAlphabet a k t),
      fiber ((P.absorbFacePartition Q ht).restrict e.val) p = Q.cell e q :=
  exists_fiber_absorbFacePartition_eq_cell P Q ht hQ.capturesHierarchy hk e q hq

/-- A concrete witness refinement composes with the complete-profile
encoding and yields a bounded actual hierarchy with the exact same polyads. -/
example {r : ℕ} (P : Labeling V (k - 1) a) (hk : 2 ≤ k)
    (S : ∀ X : Face (k - 1) I, Fin r → Finset (LocalVertices V X.val)) :
    let B := (∏ j ∈ Finset.Icc 1 (k - 1), a j ^ (k - 1).choose j) * 2 ^ r
    let Q := P.asFacePartition.refineWitnesses S
    ∃ A : Labeling V (k - 1) (absorbedAlphabet a k B), A.Refines P ∧
      ∀ e : Face k I, ∀ x : LocalVertices V e.val,
        fiber (A.restrict e.val) (ofAssignment (A.restrict e.val) x) =
          Q.cell e (Q.profile e x) := by
  intro B Q
  have ht : ∀ X, Q.size X ≤ B := by
    intro X
    exact (P.asFacePartition.refineWitnesses_size_le S X).trans
      (Nat.mul_le_mul_right (2 ^ r) (asFacePartition_size_le P X))
  have hQ : Q.CapturesHierarchy P :=
    (P.asFacePartition.refineWitnesses_refines S).capturesHierarchy
  refine ⟨P.absorbFacePartition Q ht, absorbFacePartition_refines P Q ht hQ, ?_⟩
  exact fun e x => fiber_absorbFacePartition_eq_cell P Q ht hQ hk e x

end SingletonTransfer.Regularity.Phase21EncodingChecks
