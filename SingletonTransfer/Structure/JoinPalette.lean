module

public import SingletonTransfer.Structure.Join
public import SingletonTransfer.Constructions.OrdinaryRoot
public import SingletonTransfer.Palette.SharpCollision

/-!
# Exact bridge from finite joins to the root-extension palette

Collapsing each root class gives the paper's root palette.  The ordinary
join is exactly the rainbow part of its pullback.  This identity connects
the concrete finite graph to the already verified weighted polynomial and
collision bounds.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u v
variable {k q : ℕ} {D : Type u} {R : Fin q → Type v}
  [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

def joinCollapse : JoinVertex D R → D ⊕ Fin q
  | Sum.inl x => Sum.inl x
  | Sum.inr x => Sum.inr x.1

omit [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
@[simp] theorem joinCollapse_eq_inl (x : JoinVertex D R) (d : D) :
    joinCollapse x = Sum.inl d ↔ x = Sum.inl d := by
  cases x <;> simp [joinCollapse]

omit [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
@[simp] theorem joinCollapse_eq_inr (x : JoinVertex D R) (i : Fin q) :
    joinCollapse x = Sum.inr i ↔ joinRootLabel x = some i := by
  cases x <;> simp [joinCollapse, joinRootLabel]

omit [Fintype D] [∀ i, Fintype (R i)] in
theorem rootAdmissible_tuple_iff (t : Fin k → JoinVertex D R)
    (ht : Function.Injective t) :
    RootAdmissible joinRootLabel (tupleEdge t) ↔
      Palette.HasRoot (joinCollapse ∘ t) ∧ Palette.DistinctRoots (joinCollapse ∘ t) := by
  constructor
  · rintro ⟨⟨x, hx, hroot⟩, hdistinct⟩
    constructor
    · obtain ⟨i, rfl⟩ := mem_tupleEdge.mp hx
      cases hx : t i with
      | inl d => exact (hroot (by simp [hx])).elim
      | inr r => exact ⟨i, r.1, by simp [hx, joinCollapse]⟩
    · intro i j r hi hj
      apply ht
      have hli := (joinCollapse_eq_inr (t i) r).mp hi
      have hlj := (joinCollapse_eq_inr (t j) r).mp hj
      exact hdistinct (t i) (mem_tupleEdge_self _ _) (t j) (mem_tupleEdge_self _ _)
        (hli.trans hlj.symm) (by simp [hli])
  · rintro ⟨hroot, hdistinct⟩
    constructor
    · obtain ⟨i, r, hi⟩ := hroot
      refine ⟨t i, mem_tupleEdge_self _ _, ?_⟩
      rw [(joinCollapse_eq_inr (t i) r).mp hi]
      exact Option.some_ne_none _
    · intro x hx y hy hlabel hn
      obtain ⟨i, rfl⟩ := mem_tupleEdge.mp hx
      obtain ⟨j, rfl⟩ := mem_tupleEdge.mp hy
      cases hr : joinRootLabel (t i) with
      | none => exact (hn hr).elim
      | some r =>
        have hi := (joinCollapse_eq_inr (t i) r).mpr hr
        have hj := (joinCollapse_eq_inr (t j) r).mpr (hlabel.symm.trans hr)
        exact congrArg t (hdistinct i j r hi hj)

theorem canonicalJoin_toPalette (B : KGraph k D) :
    (canonicalJoin B R).toPalette =
      ((B.toPalette.rootExtension q).clone (joinCollapse : JoinVertex D R → D ⊕ Fin q)).rainbowPart := by
  apply congrArg Palette.mk
  ext t
  change t ∈ (canonicalJoin B R).toPalette.tuples ↔
    t ∈ (((B.toPalette.rootExtension q).clone
      (joinCollapse : JoinVertex D R → D ⊕ Fin q)).rainbowPart).tuples
  rw [Palette.mem_rainbowPart, Palette.mem_clone]
  constructor
  · intro ht
    have hinj := (canonicalJoin B R).toPalette_rainbow t ht
    refine ⟨?_, hinj⟩
    have hedge := mem_toPalette.mp ht
    rcases Finset.mem_union.mp hedge with hdata | hroot
    · obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hdata
      have hall : ∀ i, ∃ d ∈ s, Sum.inl d = t i := by
        intro i
        exact Finset.mem_image.mp (he.symm ▸ mem_tupleEdge_self t i)
      choose f hf hft using hall
      have hfun : (Sum.inl : D → JoinVertex D R) ∘ f = t := funext hft
      have hfs : tupleEdge f = s := by
        apply Finset.image_injective (f := (Sum.inl : D → JoinVertex D R)) Sum.inl_injective
        rw [← tupleEdge_comp, hfun, he]
      apply Palette.mem_rootExtension.mpr
      left
      refine ⟨f, mem_toPalette.mpr (hfs.symm ▸ hs), ?_⟩
      funext i
      simp only [Function.comp_apply, ← hft i, joinCollapse]
    · exact Palette.mem_rootExtension.mpr
        (Or.inr ((rootAdmissible_tuple_iff t hinj).mp ((mem_joinCrossEdges _).mp hroot).2))
  · rintro ⟨ht, hinj⟩
    apply mem_toPalette.mpr
    rcases Palette.mem_rootExtension.mp ht with ⟨s, hs, hst⟩ | hroot
    · have hfun : t = (Sum.inl : D → JoinVertex D R) ∘ s := by
        funext i
        exact (joinCollapse_eq_inl (t i) (s i)).mp (congrFun hst i).symm
      rw [hfun, tupleEdge_comp, mem_canonicalJoin_dataEdge]
      exact mem_toPalette.mp hs
    · apply joinCrossEdges_subset_canonicalJoin B
      exact (mem_joinCrossEdges _).mpr ⟨tupleEdge_card t hinj,
        (rootAdmissible_tuple_iff t hinj).mpr hroot⟩

def canonicalJoin_paletteHom (B : KGraph k D) :
    Palette.Hom (canonicalJoin B R).toPalette (B.toPalette.rootExtension q) where
  toFun := joinCollapse
  map_tuple := by
    intro t ht
    rw [canonicalJoin_toPalette] at ht
    exact Palette.mem_clone.mp (Palette.mem_rainbowPart.mp ht).1

end SingletonTransfer.KGraph
