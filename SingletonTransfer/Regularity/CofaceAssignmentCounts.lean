module

public import SingletonTransfer.Regularity.PartiteEmbedding
public import SingletonTransfer.Regularity.OriginalHostPrefixDensity

/-! # Splitting an actual crossing coface into its prefix and last class -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.LocalVertices

open Finset

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I] {V : I → Type v}

def insertAssignment {X : Finset I} (i : I) (x : LocalVertices V X) (v : V i) :
    LocalVertices V (insert i X) := fun j =>
  if h : j.val = i then Eq.mp (congrArg V h.symm) v
  else x ⟨j.val, (mem_insert.mp j.property).resolve_left h⟩

@[simp] theorem insertAssignment_same {X : Finset I} (i : I)
    (x : LocalVertices V X) (v : V i) :
    insertAssignment i x v ⟨i, mem_insert_self i X⟩ = v := by
  unfold insertAssignment
  rw [dite_eq_left rfl]
  rfl

@[simp] theorem insertAssignment_other {X : Finset I} (i : I) (hi : i ∉ X)
    (x : LocalVertices V X) (v : V i) (j : X) :
    insertAssignment i x v ⟨j.val, mem_insert_of_mem j.property⟩ = x j := by
  have hji : j.val ≠ i := fun h => hi (h ▸ j.property)
  simp only [insertAssignment, dite_eq_right hji]

def cofaceAssignmentEquiv {X : Finset I} (i : I) (hi : i ∉ X) :
    LocalVertices V X × V i ≃ LocalVertices V (insert i X) where
  toFun p := insertAssignment i p.1 p.2
  invFun x := (restrict (subset_insert i X) x, x ⟨i, mem_insert_self i X⟩)
  left_inv p := by
    apply Prod.ext
    · funext j
      exact insertAssignment_other i hi p.1 p.2 j
    · exact insertAssignment_same i p.1 p.2
  right_inv x := by
    funext j
    by_cases hji : j.val = i
    · rcases j with ⟨j, hj⟩
      dsimp only at hji
      subst j
      exact insertAssignment_same i _ _
    · simp only [insertAssignment, dite_eq_right hji, restrict]

theorem toEdge_insertAssignment {X : Finset I} (i : I) (hi : i ∉ X)
    (x : LocalVertices V X) (v : V i) :
    toEdge (insertAssignment i x v) = insert (⟨i, v⟩ : Sigma V) (toEdge x) := by
  ext z
  rcases z with ⟨j, w⟩
  by_cases hji : j = i
  · subst j
    rw [mem_toEdge]
    conv_rhs => rw [mem_insert, mem_toEdge]
    constructor
    · rintro ⟨h, hv⟩
      have hvw : v = w := (insertAssignment_same i x v).symm.trans hv
      exact Or.inl (congrArg (Sigma.mk i) hvw.symm)
    · rintro (he | ⟨hx, _⟩)
      · have hwv : w = v := sigma_mk_injective he
        subst w
        exact ⟨mem_insert_self i X, insertAssignment_same i x v⟩
      · exact False.elim (hi hx)
  · have hneq : (⟨j, w⟩ : Sigma V) ≠ ⟨i, v⟩ :=
      fun h => hji (congrArg Sigma.fst h)
    simp only [mem_toEdge, mem_insert, hji, false_or, hneq]
    constructor
    · rintro ⟨hj, he⟩
      exact ⟨hj, (insertAssignment_other i hi x v ⟨j, hj⟩).symm.trans he⟩
    · rintro ⟨hj, he⟩
      exact ⟨hj, (insertAssignment_other i hi x v ⟨j, hj⟩).trans he⟩

variable [∀ i, Fintype (V i)] {Host : Type w} [Fintype Host] [DecidableEq Host]

omit [Fintype Host] in
theorem coface_pair_count {s : ℕ} (G : KGraph (s + 1) Host) (emb : Sigma V ↪ Host)
    (e : Face s I) (i : I) (hi : i ∉ e.val) :
    ((univ.filter fun p : LocalVertices V e.val × V i =>
      insert (emb ⟨i, p.2⟩) ((toEdge p.1).image emb) ∈ G.edges).card) =
      ((univ.filter fun x : LocalVertices V (insert i e.val) =>
        (toEdge x).image emb ∈ G.edges).card) := by
  apply card_bij (fun p _ => cofaceAssignmentEquiv i hi p)
  · intro p hp
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change (toEdge (insertAssignment i p.1 p.2)).image emb ∈ G.edges
    rw [toEdge_insertAssignment i hi, image_insert]
    exact (mem_filter.mp hp).2
  · intro p _ q _ hpq
    exact (cofaceAssignmentEquiv i hi).injective hpq
  · intro x hx
    refine ⟨(cofaceAssignmentEquiv i hi).symm x, ?_,
      (cofaceAssignmentEquiv i hi).apply_symm_apply x⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have he := congrArg (fun z => (toEdge z).image emb)
      ((cofaceAssignmentEquiv i hi).apply_symm_apply x)
    change (toEdge (insertAssignment i _ _)).image emb = _ at he
    rw [toEdge_insertAssignment i hi, image_insert] at he
    rw [he]
    exact (mem_filter.mp hx).2

end SingletonTransfer.Regularity.LocalVertices
