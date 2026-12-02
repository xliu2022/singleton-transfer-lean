module

public import SingletonTransfer.Regularity.ProfileRankExtension
public import SingletonTransfer.Regularity.RankTwoReducedPartition

/-!
# Actual top-face classes over one fixed coherent lower profile

The reduced face classes consist of the hierarchy's top labels. Fixing
one global lower profile turns every independent tuple of these labels
into a genuine full hierarchy cell. In particular, different constituents
share exactly the same labels on every overlapping lower face.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  {r : ℕ} {a : ℕ → ℕ}

/-- The actual top labels form the reduced codimension-one classes. -/
abbrev Labeling.topFacePartition (P : Labeling V (r + 1) a)
    (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e)) :
    FacePartition (r + 2) I V where
  size _ := a (r + 1)
  size_pos _ := hatop
  label e := P.topLabel e
  label_surjective := hsurj

variable (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
  (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))

/-- Every independent constituent tuple has a genuine global top section. -/
theorem exists_topSection_of_tuple (e : Face (r + 2) I)
    (z : (P.topFacePartition hatop hsurj).Profile e) :
    ∃ χ : Face (r + 1) I → Fin (a (r + 1)),
      ∀ i, χ (KGraph.faceTuple e.val e.property i) = z i := by
  let z' : Fin (r + 2) → Fin (a (r + 1)) := fun i => z i
  let χ : Face (r + 1) I → Fin (a (r + 1)) :=
    Function.extend (KGraph.faceTuple e.val e.property) z' (fun _ => ⟨0, hatop⟩)
  exact ⟨χ, fun i => (KGraph.faceTuple_injective e.val e.property).extend_apply z' _ i⟩

/-- There are exactly k independent top labels on a k-face. -/
theorem topFacePartition_profile_card (e : Face (r + 2) I) :
    Fintype.card ((P.topFacePartition hatop hsurj).Profile e) =
      a (r + 1) ^ (r + 2) := by
  rw [FacePartition.profile_card]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable [∀ i, Fintype (V i)]

/-- One coherent lower profile and one top section specify exactly the
same actual cell as the complete hierarchy profile. -/
theorem topFacePartition_cellEdges_section
    (p : Profile I r a) (χ : Face (r + 1) I → Fin (a (r + 1)))
    (e : Face (r + 2) I) :
    (P.topFacePartition hatop hsurj).cellEdges e
      (relation (P.truncate (Nat.le_succ r)) p e.val)
      (fun i => χ (KGraph.faceTuple e.val e.property i)) =
        relation P (extendProfile p χ) e.val := by
  ext x
  rw [FacePartition.mem_cellEdges, FacePartition.mem_cell_iff, mem_relation_extendProfile]
  apply and_congr_right
  intro _
  constructor
  · intro h X hX
    obtain ⟨i, rfl⟩ := KGraph.faceTuple_surjective e.val e.property (by omega) X hX
    exact h i
  · intro h i
    exact h (KGraph.faceTuple e.val e.property i)
      (KGraph.faceTuple_subset e.val e.property i)

/-- Every independent reduced tuple is the actual cell of a complete
profile extending the prescribed lower profile. -/
theorem topFacePartition_exists_profile_cell
    (p : Profile I r a) (e : Face (r + 2) I)
    (z : (P.topFacePartition hatop hsurj).Profile e) :
    ∃ p' : Profile I (r + 1) a,
      truncateProfile p' (Nat.le_succ r) = p ∧
        (P.topFacePartition hatop hsurj).cellEdges e
          (relation (P.truncate (Nat.le_succ r)) p e.val) z = relation P p' e.val := by
  obtain ⟨χ, hχ⟩ := exists_topSection_of_tuple P hatop hsurj e z
  have hz : z = fun i => χ (KGraph.faceTuple e.val e.property i) :=
    funext (fun i => (hχ i).symm)
  exact ⟨extendProfile p χ, truncateProfile_extendProfile p χ, by
    rw [hz, topFacePartition_cellEdges_section]⟩

/-- Inside the fixed lower boundary, the cell of an actual point is
exactly its actual full-profile fibre. -/
theorem topFacePartition_cellEdges_eq_fiber
    (p : Profile I r a) (e : Face (r + 2) I) (x : LocalVertices V e.val)
    (hx : x ∈ relation (P.truncate (Nat.le_succ r)) p e.val) :
    (P.topFacePartition hatop hsurj).cellEdges e
      (relation (P.truncate (Nat.le_succ r)) p e.val)
      ((P.topFacePartition hatop hsurj).profile e x) =
        fiber (P.restrict e.val) (ofAssignment (P.restrict e.val) x) := by
  obtain ⟨p', _htrunc, hcell⟩ := topFacePartition_exists_profile_cell P hatop hsurj
    p e ((P.topFacePartition hatop hsurj).profile e x)
  have hxcell : x ∈ (P.topFacePartition hatop hsurj).cellEdges e
      (relation (P.truncate (Nat.le_succ r)) p e.val)
      ((P.topFacePartition hatop hsurj).profile e x) := by
    rw [FacePartition.mem_cellEdges, FacePartition.mem_cell]
    exact ⟨hx, rfl⟩
  rw [hcell, ← fiber_restrict_eq_relation] at hxcell
  have hp := (mem_fiber _ _ _).mp hxcell
  rw [hcell, ← fiber_restrict_eq_relation, ← hp]

end SingletonTransfer.Regularity.ComplexPartition
