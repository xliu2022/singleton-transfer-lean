module

public import SingletonTransfer.Regularity.ComplexDomains
public import Mathlib.Data.Sum.Order

/-!
# Two copies of a complex with a shared face

Indices on the selected face are shared, and every other index has two
copies. Each copied face is injective under the map to its original types.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I]

/-- Keep one full copy of the indices and add a second copy off `X`. -/
abbrev DoubleIndex (X : Finset I) := I ⊕ₗ {i : I // i ∉ X}

/-- Use one equality instance throughout the actual doubled relation system. -/
instance instDecidableEqDoubleIndex (X : Finset I) : DecidableEq (DoubleIndex X) :=
  Classical.decEq _

/-- The original cluster type of a doubled index. -/
def doubledType (X : Finset I) : DoubleIndex X → I
  | Sum.inl i => i
  | Sum.inr i => i.val

/-- The first copy of all indices. -/
def leftCopy (X : Finset I) (i : I) : DoubleIndex X := Sum.inl i

/-- The second copy, identified with the first on the shared face. -/
def rightCopy (X : Finset I) (i : I) : DoubleIndex X :=
  if hi : i ∈ X then Sum.inl i else Sum.inr ⟨i, hi⟩

omit [DecidableEq I] in
@[simp] theorem doubledType_leftCopy (X : Finset I) (i : I) :
    doubledType X (leftCopy X i) = i := rfl

@[simp] theorem doubledType_rightCopy (X : Finset I) (i : I) :
    doubledType X (rightCopy X i) = i := by
  by_cases hi : i ∈ X <;> simp [rightCopy, hi, doubledType]

omit [DecidableEq I] in
theorem leftCopy_injective (X : Finset I) : Function.Injective (leftCopy X) :=
  (show Function.LeftInverse (doubledType X) (leftCopy X) from
    doubledType_leftCopy X).injective

theorem rightCopy_injective (X : Finset I) : Function.Injective (rightCopy X) :=
  (show Function.LeftInverse (doubledType X) (rightCopy X) from
    doubledType_rightCopy X).injective

@[simp] theorem leftCopy_eq_rightCopy_iff (X : Finset I) (i j : I) :
    leftCopy X i = rightCopy X j ↔ i = j ∧ i ∈ X := by
  constructor
  · intro h
    have hij := congrArg (doubledType X) h
    simp only [doubledType_leftCopy, doubledType_rightCopy] at hij
    refine ⟨hij, ?_⟩
    subst j
    by_contra hi
    simp [leftCopy, rightCopy, hi] at h
  · rintro ⟨rfl, hi⟩
    unfold leftCopy rightCopy
    exact (dite_eq_left (α := DoubleIndex X)
      (t := fun _ => Sum.inl i) (e := fun h => Sum.inr ⟨i, h⟩) hi).symm

@[simp] theorem image_type_leftCopy (X Y : Finset I) :
    (Y.image (leftCopy X)).image (doubledType X) = Y := by
  simp [Finset.image_image, Function.comp_def]

@[simp] theorem image_type_rightCopy (X Y : Finset I) :
    (Y.image (rightCopy X)).image (doubledType X) = Y := by
  simp [Finset.image_image, Function.comp_def]

omit [DecidableEq I] in
private theorem injOn_image_of_leftInverse {J : Type*} [DecidableEq J]
    {f : J → I} {g : I → J}
    (h : Function.LeftInverse f g) (Y : Finset I) : Set.InjOn f (Y.image g) := by
  intro a ha b hb heq
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  rw [h i, h j] at heq
  exact congrArg g heq

omit [DecidableEq I] in
theorem doubledType_injOn_left (X Y : Finset I) :
    Set.InjOn (doubledType X) (Y.image (leftCopy X)) :=
  injOn_image_of_leftInverse (doubledType_leftCopy X) Y

theorem doubledType_injOn_right (X Y : Finset I) :
    Set.InjOn (doubledType X) (Y.image (rightCopy X)) :=
  injOn_image_of_leftInverse (doubledType_rightCopy X) Y

/-- Both copies of every face, with shared faces counted once. -/
def doubledFaces (X : Finset I) (H : Finset (Finset I)) :
    Finset (Finset (DoubleIndex X)) :=
  H.image (fun Y => Y.image (leftCopy X)) ∪
    H.image (fun Y => Y.image (rightCopy X))

@[simp] theorem mem_doubledFaces (X : Finset I) (H : Finset (Finset I))
    (Z : Finset (DoubleIndex X)) :
    Z ∈ doubledFaces X H ↔
      (∃ Y ∈ H, Y.image (leftCopy X) = Z) ∨
      (∃ Y ∈ H, Y.image (rightCopy X) = Z) := by
  simp only [doubledFaces, Finset.mem_union, Finset.mem_image]

theorem doubledFaces_locally_injective (X : Finset I) (H : Finset (Finset I))
    {Z : Finset (DoubleIndex X)} (hZ : Z ∈ doubledFaces X H) :
    Set.InjOn (doubledType X) Z := by
  rcases (mem_doubledFaces X H Z).mp hZ with ⟨Y, _, rfl⟩ | ⟨Y, _, rfl⟩
  · exact doubledType_injOn_left X Y
  · exact doubledType_injOn_right X Y

theorem doubledFaces_image_mem (X : Finset I) (H : Finset (Finset I))
    {Z : Finset (DoubleIndex X)} (hZ : Z ∈ doubledFaces X H) :
    Z.image (doubledType X) ∈ H := by
  rcases (mem_doubledFaces X H Z).mp hZ with ⟨Y, hY, rfl⟩ | ⟨Y, hY, rfl⟩
  · simpa using hY
  · simpa using hY

theorem doubledFaces_card_pos (X : Finset I) (H : Finset (Finset I))
    (hH : ∀ Y ∈ H, 0 < Y.card)
    {Z : Finset (DoubleIndex X)} (hZ : Z ∈ doubledFaces X H) : 0 < Z.card := by
  rw [← Finset.card_image_of_injOn (doubledFaces_locally_injective X H hZ)]
  exact hH _ (doubledFaces_image_mem X H hZ)

private theorem image_back_of_subset {J : Type*} [DecidableEq J]
    {f : J → I} {g : I → J} (h : Function.LeftInverse f g)
    (Y : Finset I) (Z : Finset J) (hZ : Z ⊆ Y.image g) :
    (Z.image f).image g = Z := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (hZ hj)
    subst j
    simpa only [h i] using hj
  · intro hz
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (hZ hz)
    refine Finset.mem_image.mpr ⟨f z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    subst z
    rw [h i]

/-- Downward closure survives copying and identifying the shared face. -/
theorem DownClosed.doubledFaces {H : Finset (Finset I)} (hH : DownClosed H)
    (X : Finset I) : DownClosed (doubledFaces X H) := by
  intro Z hZ W hWZ hW
  have hInj := (doubledFaces_locally_injective X H hZ).mono hWZ
  have hcard : 0 < (W.image (doubledType X)).card := by
    rwa [Finset.card_image_of_injOn hInj]
  have hmem : W.image (doubledType X) ∈ H :=
    hH _ (doubledFaces_image_mem X H hZ) _ (Finset.image_subset_image hWZ) hcard
  rcases (mem_doubledFaces X H Z).mp hZ with ⟨Y, _, rfl⟩ | ⟨Y, _, rfl⟩
  · exact (mem_doubledFaces X H W).mpr (Or.inl ⟨_, hmem,
      image_back_of_subset (doubledType_leftCopy X) Y W hWZ⟩)
  · exact (mem_doubledFaces X H W).mpr (Or.inr ⟨_, hmem,
      image_back_of_subset (doubledType_rightCopy X) Y W hWZ⟩)

theorem image_left_eq_right_iff (X Y Z : Finset I) :
    Y.image (leftCopy X) = Z.image (rightCopy X) ↔ Y = Z ∧ Y ⊆ X := by
  constructor
  · intro h
    have hYZ := congrArg (Finset.image (doubledType X)) h
    simp only [image_type_leftCopy, image_type_rightCopy] at hYZ
    refine ⟨hYZ, ?_⟩
    intro i hi
    have him : leftCopy X i ∈ Z.image (rightCopy X) := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp him
    exact ((leftCopy_eq_rightCopy_iff X i j).mp heq.symm).2
  · rintro ⟨rfl, hYX⟩
    apply Finset.image_congr
    intro i hi
    exact (leftCopy_eq_rightCopy_iff X i i).mpr ⟨rfl, hYX hi⟩

end SingletonTransfer.Regularity.PartiteComplex
