module

public import SingletonTransfer.Regularity.FaceRegularity
public import SingletonTransfer.Regularity.FaceEnergyTransfer

/-!
# Transport through exact actual partition cells

Different label types can encode the same partition of actual assignments.
The cell containing each point, its host density, and its regularity then
agree exactly. The bad-assignment and density-change sets below provide a
common interface for face partitions and complete hierarchical profiles.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w z

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] {A : Type v} {B : Type w}

/-- Equality of the induced equivalence relations identifies each actual cell. -/
theorem labelCell_eq_of_same_fibers {p : X → A} {q : X → B}
    (h : ∀ x y, p x = p y ↔ q x = q y) (x : X) :
    labelCell p (p x) = labelCell q (q x) := by
  ext y
  simp only [mem_labelCell, h]

variable [DecidableEq X]

/-- Actual points whose containing cell fails regularity. -/
def irregularAssignments (p : X → A) (E : Finset X) (test : Finset X → Prop)
    (δ : ℝ) : Finset X :=
  Finset.univ.filter fun x => ¬ RegularOn E (labelCell p (p x)) test
    (relativeDensity E (labelCell p (p x))) δ

@[simp] theorem mem_irregularAssignments (p : X → A) (E : Finset X)
    (test : Finset X → Prop) (δ : ℝ) (x : X) :
    x ∈ irregularAssignments p E test δ ↔
      ¬ RegularOn E (labelCell p (p x)) test
        (relativeDensity E (labelCell p (p x))) δ := by
  simp only [irregularAssignments, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Relabelling the same actual cells leaves the exceptional set unchanged. -/
theorem irregularAssignments_eq_of_same_fibers {p : X → A} {q : X → B}
    (h : ∀ x y, p x = p y ↔ q x = q y) (E : Finset X)
    (test : Finset X → Prop) (δ : ℝ) :
    irregularAssignments p E test δ = irregularAssignments q E test δ := by
  ext x
  simp only [mem_irregularAssignments, labelCell_eq_of_same_fibers h]

/-- Actual points where two containing-cell densities differ by at least `η`. -/
def densityChangeAssignments (p : X → A) (q : X → B) (E : Finset X)
    (η : ℝ) : Finset X :=
  Finset.univ.filter fun x =>
    η ≤ |relativeDensity E (labelCell q (q x)) -
      relativeDensity E (labelCell p (p x))|

@[simp] theorem mem_densityChangeAssignments (p : X → A) (q : X → B)
    (E : Finset X) (η : ℝ) (x : X) :
    x ∈ densityChangeAssignments p q E η ↔
      η ≤ |relativeDensity E (labelCell q (q x)) -
        relativeDensity E (labelCell p (p x))| := by
  simp only [densityChangeAssignments, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Both encodings may be changed independently without altering the event. -/
theorem densityChangeAssignments_eq_of_same_fibers
    {C : Type z} {D : Type*} {p : X → A} {p' : X → B}
    {q : X → C} {q' : X → D}
    (hp : ∀ x y, p x = p y ↔ p' x = p' y)
    (hq : ∀ x y, q x = q y ↔ q' x = q' y) (E : Finset X) (η : ℝ) :
    densityChangeAssignments p q E η = densityChangeAssignments p' q' E η := by
  ext x
  simp only [mem_densityChangeAssignments, labelCell_eq_of_same_fibers hp,
    labelCell_eq_of_same_fibers hq]

namespace FacePartition

variable {k : ℕ} {I : Type u} [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]

/-- The normalized face-partition bad mass is the exact bad-assignment fraction. -/
theorem badMass_eq_irregularAssignments_card_div (P : FacePartition k I V)
    (e : Face k I) (E : Finset (LocalVertices V e.val)) (q : ℕ) (δ : ℝ) :
    P.badMass e E q δ =
      ((irregularAssignments (P.profile e) E (FaceTest q e) δ).card : ℝ) /
        Fintype.card (LocalVertices V e.val) := by
  rw [P.badMass_eq_irregularMass_div, P.irregularMass_eq_card]
  simp only [irregularAssignments, labelCell_profile]

/-- The generic density event agrees with the existing actual-polyad event. -/
theorem densityChangeAssignments_profile (P Q : FacePartition k I V)
    (e : Face k I) (E : Finset (LocalVertices V e.val)) (η : ℝ) :
    densityChangeAssignments (P.profile e) (Q.profile e) E η =
      densityChangeSet P Q e E η := by
  ext x
  simp only [mem_densityChangeAssignments, mem_densityChangeSet, labelCell_profile]

end FacePartition

end SingletonTransfer.Regularity
