module

public import SingletonTransfer.Regularity.RankTruncation

/-!
# Adding one actual layer to a label hierarchy

New labels are attached only at the new rank. Every lower label remains
unchanged, and each new cell is the prescribed colour fibre inside the
old lower-profile boundary.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {r : ℕ} {a : ℕ → ℕ}

/-- View a face of the newly added rank as a selected face. -/
abbrev topFace (e : Face (r + 1) I) : ↥(completeFaces (I := I) (r + 1)) :=
  ⟨e.val, (mem_completeFaces (r + 1) e.val).mpr ⟨by rw [e.property]; omega,
    e.property.le⟩⟩

@[simp] theorem topFace_val (e : Face (r + 1) I) : (topFace e).val = e.val := rfl

/-- The own-label of a new-rank face, with its alphabet expressed at that rank. -/
def topProfileLabel (p : Profile I (r + 1) a) (e : Face (r + 1) I) : Fin (a (r + 1)) :=
  Fin.cast (congrArg a e.property) (p (topFace e))

/-- Attach arbitrary actual label functions at exactly one new rank. -/
def Labeling.extend (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1))) :
    Labeling V (r + 1) a where
  label X x := if h : X.val.card ≤ r then
    P.label ⟨X.val, (mem_completeFaces r X.val).mpr
      ⟨((mem_completeFaces (r + 1) X.val).mp X.property).1, h⟩⟩ x
    else
      let he : X.val.card = r + 1 := by
        have ht := ((mem_completeFaces (r + 1) X.val).mp X.property).2
        omega
      Fin.cast (congrArg a he.symm) (L ⟨X.val, he⟩ x)

/-- Every old actual label is preserved exactly. -/
@[simp] theorem label_extend_lower (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (X : ↥(completeFaces (I := I) r)) (x : LocalVertices V X.val) :
    (P.extend L).label (rankFaceIncl (Nat.le_succ r) X) x = P.label X x := by
  have hX := ((mem_completeFaces r X.val).mp X.property).2
  dsimp only [Labeling.extend]
  split
  · rfl
  · rename_i h
    exact (h hX).elim

/-- The new label functions are used on their own rank. -/
theorem label_extend_top (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    (P.extend L).label (topFace e) x =
      Fin.cast (congrArg a e.property.symm) (L e x) := by
  have hX : ¬ e.val.card ≤ r := by rw [e.property]; omega
  dsimp only [Labeling.extend]
  split
  · rename_i h
    exact (hX h).elim
  · rfl

/-- Comparing a new face label with its profile has no residual casts. -/
theorem label_extend_top_eq_iff (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (p : Profile I (r + 1) a) (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    (P.extend L).label (topFace e) x = p (topFace e) ↔ L e x = topProfileLabel p e := by
  rw [label_extend_top]
  rw [Fin.ext_iff, Fin.ext_iff]
  rfl

/-- Adding a rank and discarding it recovers the original hierarchy. -/
@[simp] theorem Labeling.truncate_extend (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1))) :
    (P.extend L).truncate (Nat.le_succ r) = P := by
  cases P with
  | mk f =>
    apply congrArg Labeling.mk
    funext X x
    exact label_extend_lower ⟨f⟩ L X x

variable [∀ i, Fintype (V i)]

/-- The existing relations on all lower ranks remain the same actual sets. -/
theorem relation_extend_lower (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (p : Profile I (r + 1) a) (X : Finset I) (hX : X.card ≤ r) :
    relation (P.extend L) p X =
      relation P (truncateProfile p (Nat.le_succ r)) X := by
  rw [← relation_truncate (P.extend L) p (Nat.le_succ r) X hX,
    Labeling.truncate_extend]

/-- Adding the new rank changes no lower boundary through that rank. -/
theorem lowerDomain_extend (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (p : Profile I (r + 1) a) (X : Finset I) (hX : X.card ≤ r + 1) :
    lowerDomain (relation (P.extend L) p) X =
      lowerDomain (relation P (truncateProfile p (Nat.le_succ r))) X := by
  rw [← lowerDomain_truncate (P.extend L) p (Nat.le_succ r) X hX,
    Labeling.truncate_extend]

/-- The boundary of a new-rank face is precisely the old lower-profile relation. -/
theorem lowerDomain_extend_top (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (p : Profile I (r + 1) a) (e : Face (r + 1) I) :
    lowerDomain (relation (P.extend L) p) e.val =
      relation P (truncateProfile p (Nat.le_succ r)) e.val := by
  rw [lowerDomain_extend P L p e.val e.property.le,
    lowerDomain_eq_relation_of_rank_lt P _ e.val (by rw [e.property]; omega)]

/-- New actual cells are the chosen colour fibres inside the unchanged boundary. -/
theorem relation_extend_top (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (p : Profile I (r + 1) a) (e : Face (r + 1) I) :
    relation (P.extend L) p e.val =
      (relation P (truncateProfile p (Nat.le_succ r)) e.val).filter
        (fun x => L e x = topProfileLabel p e) := by
  calc
    _ = (lowerDomain (relation (P.extend L) p) e.val).filter
        (fun x => (P.extend L).label (topFace e) x = p (topFace e)) :=
      relation_eq_filter_lowerDomain (P.extend L) p (topFace e)
    _ = _ := by
      rw [lowerDomain_extend_top]
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => label_extend_top_eq_iff P L p e x

end SingletonTransfer.Regularity.ComplexPartition
