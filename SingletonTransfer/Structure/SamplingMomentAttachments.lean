module

public import SingletonTransfer.Structure.SamplingPairAttachments
public import SingletonTransfer.Structure.PairMomentPattern

/-!
# Fresh coordinate blocks for repeated pair-degree factors

The block index is arbitrary.  Different blocks may have the same pair of
old endpoints: they share the old pair coordinate and have disjoint private
coordinates.  This is the coordinate geometry needed for mixed powers.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon.MomentAttachment

open MeasureTheory Sampling KGraph Function
open scoped BigOperators unitInterval

universe u v
variable {n : ℕ} {V : Type u} {T : Type v} [DecidableEq V]

abbrev Pair (V : Type u) := PairAttachment.Pair V
abbrev Vertex (n : ℕ) (V : Type u) (T : Type v) := V ⊕ (T × Fin (n + 1))

def oldEmbedding : V ↪ Vertex n V T := Function.Embedding.inl

def edgeTuple (endpoints : T → Pair V) (i : T) : Fin (n + 3) → Vertex n V T :=
  Fin.cons (Sum.inl (endpoints i).val.1)
    (Fin.cons (Sum.inl (endpoints i).val.2) (fun j => Sum.inr (i, j)))

theorem edgeTuple_injective (endpoints : T → Pair V) (i : T) :
    Function.Injective (edgeTuple (n := n) endpoints i) := by
  let back : Vertex n V T → Fin (n + 3) := Sum.elim
    (fun v => if v = (endpoints i).val.1 then 0 else 1) (fun a => a.2.succ.succ)
  apply Function.LeftInverse.injective (g := back)
  intro j
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j
  · simp [back, edgeTuple]
  · simp [back, edgeTuple, (endpoints i).property.symm]
  · simp [back, edgeTuple]

def edgeEmbedding (endpoints : T → Pair V) (i : T) : Fin (n + 3) ↪ Vertex n V T :=
  ⟨edgeTuple endpoints i, edgeTuple_injective endpoints i⟩

@[simp] theorem edgeEmbedding_zero (endpoints : T → Pair V) (i : T) :
    edgeEmbedding (n := n) endpoints i 0 = Sum.inl (endpoints i).val.1 := rfl

@[simp] theorem edgeEmbedding_one (endpoints : T → Pair V) (i : T) :
    edgeEmbedding (n := n) endpoints i 1 = Sum.inl (endpoints i).val.2 := rfl

@[simp] theorem edgeEmbedding_fresh (endpoints : T → Pair V) (i : T) (l : Fin (n + 1)) :
    edgeEmbedding endpoints i l.succ.succ = Sum.inr (i, l) := rfl

def pairFace (endpoints : T → Pair V) (i : T) : AuxFace (n + 3) V :=
  PairAttachment.pairFace (endpoints i)

theorem map_firstPairFace (endpoints : T → Pair V) (i : T) :
    mapAuxFace (edgeEmbedding (n := n) endpoints i) (firstPairFace n) =
      mapAuxFace oldEmbedding (pairFace endpoints i) := by
  classical
  apply Subtype.ext
  simp [mapAuxFace, firstPairFace, pairFace, PairAttachment.pairFace, oldEmbedding,
    Finset.map_insert, Finset.map_singleton]

abbrev PrivateFace (n : ℕ) := PairAttachment.PrivateFace n
abbrev UsedFace (n : ℕ) (V : Type u) (T : Type v) :=
  AuxFace (n + 3) V ⊕ (T × PrivateFace n)
abbrev BlockFace (n : ℕ) (V : Type u) (T : Type v) :=
  AuxFace (n + 3) V ⊕ (T × AuxFace (n + 3) (Fin (n + 3)))

theorem tag_eq_of_fresh_mem (endpoints : T → Pair V) {i j : T} {l : Fin (n + 1)}
    {s : AuxFace (n + 3) (Fin (n + 3))}
    (h : Sum.inr (i, l) ∈ (mapAuxFace (edgeEmbedding endpoints j) s).val) : i = j := by
  obtain ⟨p, _, hp⟩ := Finset.mem_map.mp h
  revert hp
  refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun a => ?_) q) p
  · intro hp
    simp [edgeEmbedding, edgeTuple] at hp
  · intro hp
    simp [edgeEmbedding, edgeTuple] at hp
  · intro hp
    exact (congrArg Prod.fst (Sum.inr.inj hp)).symm

/-- Repeated endpoint pairs still have disjoint private-face coordinates. -/
def usedFaceEmbedding (endpoints : T → Pair V) :
    UsedFace n V T ↪ AuxFace (n + 3) (Vertex n V T) where
  toFun s := s.elim (mapAuxFace oldEmbedding)
    (fun a => mapAuxFace (edgeEmbedding endpoints a.1) a.2.val)
  inj' := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (mapAuxFace_injective oldEmbedding hab)
      | inr b =>
        change mapAuxFace oldEmbedding a = mapAuxFace (edgeEmbedding endpoints b.1) b.2.val at hab
        obtain ⟨l, hl⟩ := PairAttachment.exists_fresh_of_ne_firstPairFace b.2.val b.2.property
        have hm : Sum.inr (b.1, l) ∈ (mapAuxFace (edgeEmbedding endpoints b.1) b.2.val).val :=
          Finset.mem_map.mpr ⟨l.succ.succ, hl, rfl⟩
        rw [← hab] at hm
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
        exact (Sum.inl_ne_inr hv).elim
    | inr a =>
      cases b with
      | inl b =>
        change mapAuxFace (edgeEmbedding endpoints a.1) a.2.val = mapAuxFace oldEmbedding b at hab
        obtain ⟨l, hl⟩ := PairAttachment.exists_fresh_of_ne_firstPairFace a.2.val a.2.property
        have hm : Sum.inr (a.1, l) ∈ (mapAuxFace (edgeEmbedding endpoints a.1) a.2.val).val :=
          Finset.mem_map.mpr ⟨l.succ.succ, hl, rfl⟩
        rw [hab] at hm
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
        exact (Sum.inl_ne_inr hv).elim
      | inr b =>
        change mapAuxFace (edgeEmbedding endpoints a.1) a.2.val =
          mapAuxFace (edgeEmbedding endpoints b.1) b.2.val at hab
        obtain ⟨l, hl⟩ := PairAttachment.exists_fresh_of_ne_firstPairFace a.2.val a.2.property
        have hm : Sum.inr (a.1, l) ∈ (mapAuxFace (edgeEmbedding endpoints a.1) a.2.val).val :=
          Finset.mem_map.mpr ⟨l.succ.succ, hl, rfl⟩
        rw [hab] at hm
        have hp : a.1 = b.1 := tag_eq_of_fresh_mem endpoints hm
        rcases a with ⟨i, a⟩
        rcases b with ⟨j, b⟩
        dsimp at hp
        subst j
        exact congrArg Sum.inr
          (Prod.ext rfl (Subtype.ext (mapAuxFace_injective (edgeEmbedding endpoints i) hab)))

def usedFaceToBlock : UsedFace n V T ↪ BlockFace n V T :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    (Function.Embedding.prodMap (Function.Embedding.refl _) (Function.Embedding.subtype _))

def faceSelector (endpoints : T → Pair V) : AuxFace (n + 3) (Vertex n V T) ↪
    BlockFace n V T ⊕ AuxFace (n + 3) (Vertex n V T) :=
  completionSelector (usedFaceEmbedding endpoints) usedFaceToBlock

theorem faceSelector_old (endpoints : T → Pair V) (s : AuxFace (n + 3) V) :
    faceSelector endpoints (mapAuxFace oldEmbedding s) = Sum.inl (Sum.inl s) :=
  completionSelector_apply_image (usedFaceEmbedding endpoints) usedFaceToBlock (Sum.inl s)

theorem faceSelector_private (endpoints : T → Pair V) (i : T) (s : PrivateFace n) :
    faceSelector endpoints (mapAuxFace (edgeEmbedding endpoints i) s.val) =
      Sum.inl (Sum.inr (i, s.val)) :=
  completionSelector_apply_image (usedFaceEmbedding endpoints) usedFaceToBlock (Sum.inr (i, s))

theorem faceSelector_pair (endpoints : T → Pair V) (i : T) :
    faceSelector endpoints (mapAuxFace (edgeEmbedding (n := n) endpoints i) (firstPairFace n)) =
      Sum.inl (Sum.inl (pairFace endpoints i)) := by
  rw [map_firstPairFace, faceSelector_old]

end SingletonTransfer.Structure.Hypergraphon.MomentAttachment
