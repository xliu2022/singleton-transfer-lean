module

public import SingletonTransfer.Regularity.VertexRefinementClasses
public import SingletonTransfer.Regularity.TypeMapPullback

/-!
# Exact relations on faces with distinct parents

A refined face with distinct parent types has an actual assignment embedding
into its parent face. On those faces we restrict the old relations exactly.
Other faces receive an independent relation system: their values cannot
affect any lower condition on a face with distinct parents.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w z

attribute [local instance] Classical.propDecidable

namespace VertexRefinement

variable {I : Type u} {J : Type v} {V : I → Type w} {W : J → Type z}

/-- Distinct refined classes in the face have distinct parent types. -/
def ParentCrossing (τ : J → I) (X : Finset J) : Prop := Set.InjOn τ (↑X : Set J)

theorem ParentCrossing.mono {τ : J → I} {X Y : Finset J}
    (hX : ParentCrossing τ X) (hYX : Y ⊆ X) : ParentCrossing τ Y :=
  fun _ ha _ hb hab => hX (hYX ha) (hYX hb) hab

variable [DecidableEq I]

/-- The actual assignment map into the face of parent types. -/
def assignmentEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : ParentCrossing τ X) :
    LocalVertices W X ↪ LocalVertices V (X.image τ) :=
  (LocalVertices.mapEmbedding ι X).trans (LocalVertices.pullEquiv τ X hX).symm.toEmbedding

@[simp] theorem pull_assignmentEmbedding (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : ParentCrossing τ X) (x : LocalVertices W X) :
    LocalVertices.pull τ X (assignmentEmbedding τ ι X hX x) =
      LocalVertices.mapEmbedding ι X x :=
  (LocalVertices.pullEquiv τ X hX).apply_symm_apply _

variable [∀ j, Fintype (W j)]

/-- The product of the actual refined classes inside their parent face. -/
def assignmentBox (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : ParentCrossing τ X) : Finset (LocalVertices V (X.image τ)) :=
  Finset.univ.image (assignmentEmbedding τ ι X hX)

@[simp] theorem mem_assignmentBox (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : ParentCrossing τ X) (a : LocalVertices V (X.image τ)) :
    a ∈ assignmentBox τ ι X hX ↔
      ∃ x : LocalVertices W X, assignmentEmbedding τ ι X hX x = a := by
  simp only [assignmentBox, Finset.mem_image, Finset.mem_univ, true_and]

theorem card_assignmentBox (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (X : Finset J) (hX : ParentCrossing τ X) :
    (assignmentBox τ ι X hX).card = Fintype.card (LocalVertices W X) := by
  rw [assignmentBox, Finset.card_image_of_injective _
    (assignmentEmbedding τ ι X hX).injective, Finset.card_univ]

end VertexRefinement

namespace PartiteComplex

open LocalVertices VertexRefinement

variable {I : Type u} {J : Type v} [DecidableEq I] [DecidableEq J]
  {V : I → Type w} {W : J → Type z}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

/-- Restrict the old relations on parent-crossing faces and use the independent
completion on all other faces. No coherence is asserted for the completion. -/
def completedParentRelations (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X)) (X : Finset J) :
    Finset (LocalVertices W X) :=
  if ParentCrossing τ X then vertexPullbackRelations ι (pullbackRelations τ R) X else S X

omit [∀ i, Fintype (V i)] in
theorem completedParentRelations_of_crossing (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) :
    completedParentRelations τ ι R S X = vertexPullbackRelations ι (pullbackRelations τ R) X :=
  ite_eq_left hX

omit [∀ i, Fintype (V i)] in
theorem completedParentRelations_of_not_crossing (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ¬ ParentCrossing τ X) :
    completedParentRelations τ ι R S X = S X := ite_eq_right hX

omit [∀ i, Fintype (V i)] in
/-- Membership is the old relation evaluated at the actual embedded vertices. -/
theorem mem_completedParentRelations_of_crossing (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) (x : LocalVertices W X) :
    x ∈ completedParentRelations τ ι R S X ↔ assignmentEmbedding τ ι X hX x ∈ R (X.image τ) := by
  rw [completedParentRelations_of_crossing τ ι R S X hX,
    mem_vertexPullbackRelations, ← pull_assignmentEmbedding τ ι X hX x,
    mem_pullbackRelations_pull]

omit [∀ i, Fintype (V i)] in
/-- A completion on colliding parent faces cannot change any lower constraint
on a parent-crossing face. -/
theorem lowerDomain_completedParentRelations (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) :
    lowerDomain (completedParentRelations τ ι R S) X =
      lowerDomain (vertexPullbackRelations ι (pullbackRelations τ R)) X := by
  ext x
  simp only [mem_lowerDomain]
  constructor <;> intro hx Y hYX hY hlt
  · simpa only [completedParentRelations_of_crossing τ ι R S Y (hX.mono hYX)]
      using hx Y hYX hY hlt
  · simpa only [completedParentRelations_of_crossing τ ι R S Y (hX.mono hYX)]
      using hx Y hYX hY hlt

/-- Every actual lower-domain condition is exactly inherited on crossing faces. -/
theorem mem_lowerDomain_completedParentRelations (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) (x : LocalVertices W X) :
    x ∈ lowerDomain (completedParentRelations τ ι R S) X ↔
      assignmentEmbedding τ ι X hX x ∈ lowerDomain R (X.image τ) := by
  rw [lowerDomain_completedParentRelations τ ι R S X hX,
    mem_lowerDomain_vertexPullbackRelations,
    ← pull_assignmentEmbedding τ ι X hX x, pull_mem_lowerDomain_iff τ R X hX]

omit [∀ i, Fintype (V i)] in
/-- The fine relation is precisely the old relation inside its actual box. -/
theorem image_completedParentRelations (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) :
    (completedParentRelations τ ι R S X).image (assignmentEmbedding τ ι X hX) =
      R (X.image τ) ∩ assignmentBox τ ι X hX := by
  ext a
  simp only [Finset.mem_image, mem_completedParentRelations_of_crossing τ ι R S X hX,
    Finset.mem_inter, mem_assignmentBox]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩
  · rintro ⟨ha, x, rfl⟩
    exact ⟨x, ha, rfl⟩

theorem image_lowerDomain_completedParentRelations (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) :
    (lowerDomain (completedParentRelations τ ι R S) X).image (assignmentEmbedding τ ι X hX) =
      lowerDomain R (X.image τ) ∩ assignmentBox τ ι X hX := by
  ext a
  simp only [Finset.mem_image, mem_lowerDomain_completedParentRelations τ ι R S X hX,
    Finset.mem_inter, mem_assignmentBox]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩
  · rintro ⟨ha, x, rfl⟩
    exact ⟨x, ha, rfl⟩

omit [∀ i, Fintype (V i)] in
theorem card_completedParentRelations (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) :
    (completedParentRelations τ ι R S X).card =
      (R (X.image τ) ∩ assignmentBox τ ι X hX).card := by
  rw [← image_completedParentRelations τ ι R S X hX,
    Finset.card_image_of_injective _ (assignmentEmbedding τ ι X hX).injective]

theorem card_lowerDomain_completedParentRelations (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (X : Finset J) (hX : ParentCrossing τ X) :
    (lowerDomain (completedParentRelations τ ι R S) X).card =
      (lowerDomain R (X.image τ) ∩ assignmentBox τ ι X hX).card := by
  rw [← image_lowerDomain_completedParentRelations τ ι R S X hX,
    Finset.card_image_of_injective _ (assignmentEmbedding τ ι X hX).injective]

/-- Coherent old relations remain coherent on every parent-crossing face,
regardless of the independently supplied values elsewhere. -/
theorem completedParentRelations_subset_lowerDomain (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j))
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (S : ∀ X : Finset J, Finset (LocalVertices W X))
    (hR : ∀ Y, R Y ⊆ lowerDomain R Y) (X : Finset J) (hX : ParentCrossing τ X) :
    completedParentRelations τ ι R S X ⊆ lowerDomain (completedParentRelations τ ι R S) X := by
  intro x hx
  rw [mem_lowerDomain_completedParentRelations τ ι R S X hX]
  exact hR _ ((mem_completedParentRelations_of_crossing τ ι R S X hX x).mp hx)

end PartiteComplex
end SingletonTransfer.Regularity
