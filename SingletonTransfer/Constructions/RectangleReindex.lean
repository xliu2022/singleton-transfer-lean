module

public import SingletonTransfer.Constructions.LinearConstraintCounts

/-! # Exact coordinate transport of rectangle lower bounds -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteConstraints

universe u v w

variable {J : Type u} {K : Type v} {V : Type w}
  [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]

def reindexRelation {A : Finset J} (e : K ≃ A) (R : Finset (K → V)) :
    Finset (A → V) := R.image fun x j => x (e.symm j)

omit [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype V] in
@[simp] theorem mem_reindexRelation {A : Finset J} (e : K ≃ A)
    (R : Finset (K → V)) (y : A → V) :
    y ∈ reindexRelation e R ↔ (fun i => y (e i)) ∈ R := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa using hx
  · intro hy
    exact Finset.mem_image.mpr ⟨fun i => y (e i), hy, by simp⟩

omit [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype V] in
theorem card_reindexRelation {A : Finset J} (e : K ≃ A) (R : Finset (K → V)) :
    (reindexRelation e R).card = R.card := by
  apply Finset.card_image_of_injective
  intro x y h
  funext i
  have hi := congrFun h (e i)
  simpa using hi

omit [Fintype V] in
theorem reindexRelation_pi {A : Finset J} (e : K ≃ A) (Z : A → Finset V) :
    reindexRelation e (Fintype.piFinset fun i => Z (e i)) = Fintype.piFinset Z := by
  ext y
  simp only [mem_reindexRelation, Fintype.mem_piFinset]
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact h i
  · intro h i
    exact h (e i)

omit [Fintype V] in
theorem reindexRelation_inter_pi {A : Finset J} (e : K ≃ A)
    (R : Finset (K → V)) (Z : A → Finset V) :
    reindexRelation e R ∩ Fintype.piFinset Z =
      reindexRelation e (R ∩ Fintype.piFinset fun i => Z (e i)) := by
  ext y
  simp only [Finset.mem_inter, mem_reindexRelation, Fintype.mem_piFinset]
  rw [e.surjective.forall]

theorem rectangleLower_reindex {A : Finset J} (e : K ≃ A)
    (R : Finset (K → V)) {p ζ : ℝ}
    (hR : ∀ Z : K → Finset V, p * (Fintype.piFinset Z).card -
      ζ * (Fintype.card V : ℝ) ^ Fintype.card K ≤ (R ∩ Fintype.piFinset Z).card) :
    RectangleLower A (reindexRelation e R) p ζ := by
  intro Z
  have hcard : A.card = Fintype.card K := by
    simpa using (Fintype.card_congr e).symm
  have hpi : (Fintype.piFinset Z).card =
      (Fintype.piFinset fun i => Z (e i)).card := by
    rw [← reindexRelation_pi e Z, card_reindexRelation]
  rw [hcard, hpi, reindexRelation_inter_pi, card_reindexRelation]
  exact hR _

end SingletonTransfer.FiniteConstraints
