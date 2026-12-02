module

public import SingletonTransfer.Regularity.FacePartition
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Sigma.Basic

/-!
# Crossing vertex assignments as actual unordered sets

The ambient vertex type is the disjoint union of all clusters. A local
assignment chooses exactly one vertex from each prescribed cluster. Its
unordered image retains the cluster indices, and is in bijection with the
crossing sets having that index support.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {V : I → Type v}

/-- The cluster indices met by an actual finite vertex set. -/
def clusterSupport (E : Finset (Sigma V)) : Finset I := E.image Sigma.fst

/-- A finite vertex set meets each cluster at most once. -/
def Crossing (E : Finset (Sigma V)) : Prop := Set.InjOn Sigma.fst (E : Set (Sigma V))

theorem Crossing.mono {E F : Finset (Sigma V)} (hE : Crossing E) (hFE : F ⊆ E) :
    Crossing F := fun _ hx _ hy hxy => hE (hFE hx) (hFE hy) hxy

theorem Crossing.card_support {E : Finset (Sigma V)} (hE : Crossing E) :
    (clusterSupport E).card = E.card := Finset.card_image_of_injOn hE

namespace LocalVertices

variable {X Y : Finset I}

/-- Forget the order of a crossing assignment, preserving every cluster tag. -/
def toEdge (a : LocalVertices V X) : Finset (Sigma V) :=
  Finset.univ.image fun i : X => (⟨i.val, a i⟩ : Sigma V)

@[simp] theorem mem_toEdge (a : LocalVertices V X) (i : I) (v : V i) :
    (⟨i, v⟩ : Sigma V) ∈ toEdge a ↔ ∃ h : i ∈ X, a ⟨i, h⟩ = v := by
  simp only [toEdge, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, he⟩
    have hji := congrArg Sigma.fst he
    dsimp only at hji
    subst j
    exact ⟨hj, sigma_mk_injective he⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨i, h⟩, rfl⟩

theorem mem_toEdge_self (a : LocalVertices V X) (i : X) :
    (⟨i.val, a i⟩ : Sigma V) ∈ toEdge a :=
  (mem_toEdge a i.val (a i)).mpr ⟨i.property, rfl⟩

theorem vertexMap_injective (a : LocalVertices V X) :
    Function.Injective (fun i : X => (⟨i.val, a i⟩ : Sigma V)) := by
  intro i j h
  exact Subtype.ext (congrArg Sigma.fst h)

@[simp] theorem card_toEdge (a : LocalVertices V X) : (toEdge a).card = X.card := by
  rw [toEdge, Finset.card_image_of_injective _ (vertexMap_injective a)]
  simp

@[simp] theorem support_toEdge (a : LocalVertices V X) : clusterSupport (toEdge a) = X := by
  ext i
  simp only [clusterSupport, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, v⟩, hj, hji⟩
    dsimp only at hji
    subst j
    exact ((mem_toEdge a i v).mp hj).choose
  · intro hi
    exact ⟨⟨i, a ⟨i, hi⟩⟩, mem_toEdge_self a ⟨i, hi⟩, rfl⟩

theorem crossing_toEdge (a : LocalVertices V X) : Crossing (toEdge a) := by
  rintro ⟨i, v⟩ hv ⟨j, w⟩ hw hij
  dsimp only at hij
  subst j
  obtain ⟨hi, rfl⟩ := (mem_toEdge a i v).mp hv
  obtain ⟨hj, hw⟩ := (mem_toEdge a i w).mp hw
  exact congrArg (Sigma.mk i) hw

theorem toEdge_injective : Function.Injective (toEdge : LocalVertices V X → Finset (Sigma V)) := by
  intro a b hab
  funext i
  have h : (⟨i.val, a i⟩ : Sigma V) ∈ toEdge b := hab ▸ mem_toEdge_self a i
  obtain ⟨hi, he⟩ := (mem_toEdge b i.val (a i)).mp h
  exact he.symm

theorem toEdge_restrict_subset (hXY : X ⊆ Y) (a : LocalVertices V Y) :
    toEdge (restrict hXY a) ⊆ toEdge a := by
  rintro ⟨i, v⟩ hv
  obtain ⟨hi, he⟩ := (mem_toEdge (restrict hXY a) i v).mp hv
  exact (mem_toEdge a i v).mpr ⟨hXY hi, he⟩

theorem toEdge_restrict (hXY : X ⊆ Y) (a : LocalVertices V Y) :
    toEdge (restrict hXY a) = (toEdge a).filter (fun v => v.fst ∈ X) := by
  ext ⟨i, v⟩
  simp only [mem_toEdge, Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨⟨hXY hi, he⟩, hi⟩
  · rintro ⟨⟨_, he⟩, hi⟩
    exact ⟨hi, he⟩

/-- A subset of a crossing assignment is precisely its restriction to the
cluster indices of that subset. -/
theorem toEdge_restrict_support (a : LocalVertices V Y) (E : Finset (Sigma V))
    (hE : E ⊆ toEdge a) :
    ∃ h : clusterSupport E ⊆ Y, toEdge (restrict h a) = E := by
  have h : clusterSupport E ⊆ Y := by
    rw [← support_toEdge a]
    exact Finset.image_subset_image hE
  refine ⟨h, ?_⟩
  rw [toEdge_restrict]
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, hi⟩
    obtain ⟨w, hw, hwi⟩ := Finset.mem_image.mp hi
    have heq := crossing_toEdge a (hE hw) hv hwi
    exact heq ▸ hw
  · intro hv
    exact ⟨hE hv, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

end LocalVertices

/-- The actual crossing sets meeting exactly the prescribed clusters. -/
def CrossingSets (X : Finset I) :=
  {E : Finset (Sigma V) // Crossing E ∧ clusterSupport E = X}

namespace CrossingSets

variable {X : Finset I}

theorem exists_vertex (E : CrossingSets (V := V) X) (i : X) :
    ∃ v : V i.val, (⟨i.val, v⟩ : Sigma V) ∈ E.val := by
  have hi : i.val ∈ clusterSupport E.val := by
    rw [E.property.2]
    exact i.property
  obtain ⟨⟨j, v⟩, hv, hji⟩ := Finset.mem_image.mp hi
  dsimp only at hji
  subst j
  exact ⟨v, hv⟩

/-- Read the unique actual vertex in each cluster of a crossing set. -/
def assignment (E : CrossingSets (V := V) X) : LocalVertices V X :=
  fun i => Classical.choose (exists_vertex E i)

theorem assignment_mem (E : CrossingSets (V := V) X) (i : X) :
    (⟨i.val, E.assignment i⟩ : Sigma V) ∈ E.val :=
  Classical.choose_spec (exists_vertex E i)

@[simp] theorem toEdge_assignment (E : CrossingSets (V := V) X) :
    LocalVertices.toEdge E.assignment = E.val := by
  ext ⟨i, v⟩
  rw [LocalVertices.mem_toEdge]
  constructor
  · rintro ⟨hi, rfl⟩
    exact assignment_mem E ⟨i, hi⟩
  · intro hv
    have hi : i ∈ X := E.property.2 ▸ Finset.mem_image.mpr ⟨⟨i, v⟩, hv, rfl⟩
    refine ⟨hi, ?_⟩
    exact sigma_mk_injective (E.property.1 (assignment_mem E ⟨i, hi⟩) hv rfl)

end CrossingSets

/-- A local assignment and its unordered crossing vertex set carry the same data. -/
def localVerticesEquivCrossingSets (X : Finset I) :
    LocalVertices V X ≃ CrossingSets (V := V) X where
  toFun a := ⟨LocalVertices.toEdge a, LocalVertices.crossing_toEdge a,
    LocalVertices.support_toEdge a⟩
  invFun E := E.assignment
  left_inv _a := LocalVertices.toEdge_injective (CrossingSets.toEdge_assignment _)
  right_inv E := Subtype.ext (CrossingSets.toEdge_assignment E)

end SingletonTransfer.Regularity
