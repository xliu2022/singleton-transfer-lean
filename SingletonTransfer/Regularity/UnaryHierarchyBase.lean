module

public import SingletonTransfer.Regularity.UniformParentBlocks
public import SingletonTransfer.Regularity.ParentHierarchyPullback
public import SingletonTransfer.Regularity.InitialCompleteHierarchy
public import SingletonTransfer.Regularity.BalancedProfileEdits
public import SingletonTransfer.Regularity.ApproxEquitableCells

/-!
# The actual unary hierarchy after monochromatic vertex refinement

Arbitrary old unary labels become constants on the actual child classes.
The one-label hierarchy on these classes therefore decodes the pulled-back
old unary hierarchy exactly. Its sole complete profile has exactly the
whole assignment volume; regularity and equitability at rank one impose
no higher-face conditions. No equality of the old unary alphabet with one
is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {V : I → Type v}

/-- The unique assignment on a singleton face taking the specified value. -/
def singletonAssignment (i : I) (x : V i) : LocalVertices V ({i} : Finset I) :=
  fun j => Eq.mp (congrArg V (Finset.mem_singleton.mp j.property).symm) x

@[simp] theorem singletonAssignment_apply (i : I) (x : V i) :
    singletonAssignment i x ⟨i, Finset.mem_singleton_self i⟩ = x := rfl

/-- A singleton assignment is completely determined by its one coordinate. -/
theorem singletonAssignment_eta (i : I) (x : LocalVertices V ({i} : Finset I)) :
    singletonAssignment i (x ⟨i, Finset.mem_singleton_self i⟩) = x := by
  funext j
  rcases j with ⟨j, hj⟩
  have hji : j = i := Finset.mem_singleton.mp hj
  subst j
  rfl

end LocalVertices

namespace ComplexPartition

open PartiteComplex LocalVertices

variable {I : Type u} [Fintype I] {V : I → Type v} {a : ℕ → ℕ}

/-- The selected unary face of one parent or child class. -/
def unaryFace (i : I) : ↥(completeFaces (I := I) 1) :=
  ⟨{i}, by simp only [mem_completeFaces, Finset.card_singleton]; omega⟩

/-- Read the arbitrary old unary label on an actual vertex. -/
def Labeling.unaryColour (P : Labeling V 1 a) (i : I) (x : V i) : Fin (a 1) :=
  Fin.cast (congrArg a (Finset.card_singleton i))
    (P.label (unaryFace i) (singletonAssignment i x))

/-- Reading a unary face agrees with reading its only actual vertex. -/
theorem unaryColour_label_val (P : Labeling V 1 a) (i : I)
    (x : LocalVertices V ({i} : Finset I)) :
    (P.unaryColour i (x ⟨i, Finset.mem_singleton_self i⟩)).val =
      (P.label (unaryFace i) x).val := by
  change (P.label (unaryFace i) (singletonAssignment i
    (x ⟨i, Finset.mem_singleton_self i⟩))).val = _
  rw [singletonAssignment_eta]

/-- Every unary label can be read at any named member of its singleton face. -/
theorem label_unary_value (P : Labeling V 1 a)
    (Y : ↥(completeFaces (I := I) 1)) (x : LocalVertices V Y.val) (i : Y.val) :
    (P.label Y x).val = (P.unaryColour i.val (x i)).val := by
  rcases i with ⟨i, hi⟩
  have hY : unaryFace i = Y := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
    simpa only [Finset.card_singleton] using ((mem_completeFaces 1 Y.val).mp Y.property).2
  cases hY
  exact (unaryColour_label_val P i x).symm

/-- Every selected unary face has a unique actual index. -/
def unaryIndex (Y : ↥(completeFaces (I := I) 1)) : I :=
  Classical.choose (Finset.card_pos.mp ((mem_completeFaces 1 Y.val).mp Y.property).1)

theorem unaryIndex_mem (Y : ↥(completeFaces (I := I) 1)) : unaryIndex Y ∈ Y.val :=
  Classical.choose_spec (Finset.card_pos.mp ((mem_completeFaces 1 Y.val).mp Y.property).1)

theorem unaryFace_unaryIndex (Y : ↥(completeFaces (I := I) 1)) :
    unaryFace (unaryIndex Y) = Y := by
  have hcard : Y.val.card = 1 := by
    have h := (mem_completeFaces 1 Y.val).mp Y.property
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hindex : unaryIndex Y = i := Finset.mem_singleton.mp (hi ▸ unaryIndex_mem Y)
  apply Subtype.ext
  simpa only [unaryFace, hindex] using hi.symm

/-- Constants on each unary class specify a complete old-alphabet profile. -/
def unaryProfile (c : I → Fin (a 1)) : Profile I 1 a := fun Y =>
  ⟨(c (unaryIndex Y)).val, by
    have hcard : Y.val.card = 1 := by
      have h := (mem_completeFaces 1 Y.val).mp Y.property
      omega
    simpa only [hcard] using (c (unaryIndex Y)).isLt⟩

@[simp] theorem unaryProfile_val (c : I → Fin (a 1)) (i : I) :
    (unaryProfile c (unaryFace i)).val = (c i).val := by
  have hi : unaryIndex (unaryFace i) = i :=
    Finset.mem_singleton.mp (unaryIndex_mem (unaryFace i))
  simp only [unaryProfile, hi]

section Parent

variable {J : Type w} [Fintype J] {W : J → Type v}

/-- Singleton child faces never collide under the parent map, and read the
old unary label of their actual embedded vertex. -/
theorem unary_parentPullback_label_value
    (P : Labeling V 1 a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (d : Profile J 1 a) (Y : ↥(completeFaces (I := J) 1))
    (x : LocalVertices W Y.val) (j : Y.val) :
    ((P.parentPullback τ ι d).label Y x).val =
      (P.unaryColour (τ j.val) (ι j.val (x j))).val := by
  have hcross : Set.InjOn τ (↑Y.val : Set J) := by
    intro x hx y hy _
    have hsingle : Y.val = {unaryIndex Y} :=
      congrArg Subtype.val (unaryFace_unaryIndex Y).symm
    rw [hsingle] at hx hy
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  rw [label_parentPullback_crossing P τ ι d Y hcross]
  change (P.label (parentFace τ Y hcross) (parentEmbedding τ ι Y.val hcross x)).val = _
  rw [label_unary_value P (parentFace τ Y hcross)
    (parentEmbedding τ ι Y.val hcross x)
    ⟨τ j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩]
  exact congrArg (fun z => (P.unaryColour (τ j.val) z).val)
    (parentEmbedding_apply_parent τ ι Y.val hcross x j)

end Parent

variable [∀ i, Fintype (V i)]

/-- The complete hierarchy has exact profile balance, including empty spaces. -/
theorem balancedProfiles_completeLabeling (s : ℕ) :
    BalancedProfiles (completeLabeling V s) 0 := by
  intro p
  rw [fiber_completeLabeling, Finset.card_univ, card_completeProfile]
  simp

/-- In rank one the same actual complete hierarchy satisfies every requested
regularity schedule, exact equitability, and exact profile balance. -/
theorem completeUnaryHierarchy_properties (q : Finset I → ℕ) (δ : ℕ → ℝ) :
    RegularCells (completeLabeling V 1) q δ ∧
      EquitableCells (completeLabeling V 1) ∧
      ApproxEquitableCells (completeLabeling V 1) δ ∧
      BalancedProfiles (completeLabeling V 1) 0 := by
  refine ⟨RegularCells.of_rank_le_one _ _ _ le_rfl,
    equitableCells_completeLabeling V 1, ?_, balancedProfiles_completeLabeling 1⟩
  intro p X hX
  have h := ((mem_completeFaces 1 X.val).mp X.property).2
  omega

end ComplexPartition

namespace ParentBlocks

open ComplexPartition PartiteComplex

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {h : ℕ}

/-- Actual monochromatic child classes make every pulled-back unary label
constant. The collision-default profile is irrelevant at rank one. -/
theorem unary_pullback_label
    (P₀ : Labeling V 1 a)
    (P : ∀ i, InitialVertexPartition ∅ (P₀.unaryColour i) h)
    (d : Profile (Index P) 1 a)
    (Y : ↥(completeFaces (I := Index P) 1))
    (x : LocalVertices (VertexClass P) Y.val) :
    ((P₀.parentPullback (parent P) (coordinateEmbedding P) d).label Y x) =
      unaryProfile (fun j : Index P => (P j.1).colour j.2) Y := by
  apply Fin.ext
  rw [unary_parentPullback_label_value P₀ (parent P) (coordinateEmbedding P) d Y x
    ⟨unaryIndex Y, unaryIndex_mem Y⟩]
  exact congrArg Fin.val (coordinate_colour P (unaryIndex Y)
    (x ⟨unaryIndex Y, unaryIndex_mem Y⟩))

/-- A concrete exact unary decoder, together with the one-label regular,
equitable and perfectly balanced base on the same actual child classes.
Every choice of collision-default profile gives the same unary conclusion. -/
theorem exists_exact_decoded_unary_base
    (P₀ : Labeling V 1 a)
    (P : ∀ i, InitialVertexPartition ∅ (P₀.unaryColour i) h) :
    ∃ D : ∀ Y : ↥(completeFaces (I := Index P) 1),
      Profile Y.val 1 (fun _ => 1) → Fin (a Y.val.card),
      (∀ q δ, RegularCells (completeLabeling (VertexClass P) 1) q δ) ∧
      EquitableCells (completeLabeling (VertexClass P) 1) ∧
      (∀ δ, ApproxEquitableCells (completeLabeling (VertexClass P) 1) δ) ∧
      BalancedProfiles (completeLabeling (VertexClass P) 1) 0 ∧
      (∀ d : Profile (Index P) 1 a,
        (completeLabeling (VertexClass P) 1).Refines
          (P₀.parentPullback (parent P) (coordinateEmbedding P) d)) ∧
      (∀ (d : Profile (Index P) 1 a) Y x,
        (P₀.parentPullback (parent P) (coordinateEmbedding P) d).label Y x =
          D Y (ofAssignment ((completeLabeling (VertexClass P) 1).restrict Y.val) x)) ∧
      (∀ (d : Profile (Index P) 1 a) Y,
        changedLabels
          ((P₀.parentPullback (parent P) (coordinateEmbedding P) d).label Y)
          (fun x => D Y
            (ofAssignment ((completeLabeling (VertexClass P) 1).restrict Y.val) x)) = ∅) := by
  let D : ∀ Y : ↥(completeFaces (I := Index P) 1),
      Profile Y.val 1 (fun _ => 1) → Fin (a Y.val.card) :=
    fun Y _ => unaryProfile (fun j : Index P => (P j.1).colour j.2) Y
  refine ⟨D, ?_, equitableCells_completeLabeling _ _, ?_,
    balancedProfiles_completeLabeling 1, ?_, ?_, ?_⟩
  · intro q δ
    exact (completeUnaryHierarchy_properties q δ).1
  · intro δ
    exact (completeUnaryHierarchy_properties (fun _ => 0) δ).2.2.1
  · intro d Y x y _
    rw [unary_pullback_label, unary_pullback_label]
  · intro d Y x
    exact unary_pullback_label P₀ P d Y x
  · intro d Y
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_changedLabels _ _ _).mp hx (unary_pullback_label P₀ P d Y x)

end ParentBlocks

end SingletonTransfer.Regularity
