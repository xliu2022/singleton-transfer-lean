module

public import SingletonTransfer.Structure.HypergraphonConditionalPair
public import SingletonTransfer.Structure.SamplingKernelRestriction
public import SingletonTransfer.Structure.SamplingCoordinateBlocks
public import SingletonTransfer.Structure.CanonicalPairExtension

/-!
# Fresh vertices and proper-face coordinates for pair attachments

Every ordered pair receives its own new vertices. Only its two old vertices
and their shared pair coordinate are retained from the base sample. All other
proper-face coordinates of distinct added edges are disjoint.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon.PairAttachment

open MeasureTheory Sampling KGraph Function
open scoped BigOperators unitInterval

universe u
variable {n : ℕ} {V : Type u} [DecidableEq V]

abbrev Pair (V : Type u) := {p : V × V // p.1 ≠ p.2}
abbrev Vertex (n : ℕ) (V : Type u) := V ⊕ (Pair V × Fin (n+1))

def oldEmbedding : V ↪ Vertex n V := Function.Embedding.inl

def edgeTuple (p : Pair V) : Fin (n+3) → Vertex n V :=
  Fin.cons (Sum.inl p.val.1) (Fin.cons (Sum.inl p.val.2) (fun j => Sum.inr (p, j)))

theorem edgeTuple_injective (p : Pair V) : Function.Injective (edgeTuple (n := n) p) := by
  let back : Vertex n V → Fin (n+3) := Sum.elim
    (fun v => if v = p.val.1 then 0 else 1) (fun a => a.2.succ.succ)
  apply Function.LeftInverse.injective (g := back)
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [back, edgeTuple]
  · simp [back, edgeTuple, p.property.symm]
  · simp [back, edgeTuple]

def edgeEmbedding (p : Pair V) : Fin (n+3) ↪ Vertex n V :=
  ⟨edgeTuple p, edgeTuple_injective p⟩

@[simp] theorem edgeEmbedding_zero (p : Pair V) : edgeEmbedding (n := n) p 0 = Sum.inl p.val.1 := rfl
@[simp] theorem edgeEmbedding_one (p : Pair V) : edgeEmbedding (n := n) p 1 = Sum.inl p.val.2 := rfl
@[simp] theorem edgeEmbedding_fresh (p : Pair V) (l : Fin (n+1)) :
    edgeEmbedding p l.succ.succ = Sum.inr (p, l) := rfl

def pairFace (p : Pair V) : AuxFace (n+3) V :=
  ⟨{p.val.1, p.val.2}, by simp [p.property]⟩

theorem map_firstPairFace (p : Pair V) :
    mapAuxFace (edgeEmbedding (n := n) p) (firstPairFace n) =
      mapAuxFace oldEmbedding (pairFace p) := by
  apply Subtype.ext
  simp [mapAuxFace, firstPairFace, pairFace, oldEmbedding, Finset.map_insert, Finset.map_singleton]

/-- Every proper face other than the old pair contains a fresh vertex. -/
theorem exists_fresh_of_ne_firstPairFace (s : AuxFace (n+3) (Fin (n+3)))
    (hs : s ≠ firstPairFace n) : ∃ l : Fin (n+1), l.succ.succ ∈ s.val := by
  by_contra h
  push Not at h
  have hsub : s.val ⊆ {0, 1} := by
    intro i hi
    revert hi
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · simp
    · simp
    · exact fun hi => (h l hi).elim
  apply hs
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le hsub (by
    have h01 : (0 : Fin (n+3)) ≠ 1 := Fin.zero_ne_one
    simpa only [firstPairFace, Finset.card_pair h01] using s.property.1)

abbrev PrivateFace (n : ℕ) := {s : AuxFace (n+3) (Fin (n+3)) // s ≠ firstPairFace n}
abbrev UsedFace (n : ℕ) (V : Type u) := AuxFace (n+3) V ⊕ (Pair V × PrivateFace n)
abbrev BlockFace (n : ℕ) (V : Type u) := AuxFace (n+3) V ⊕ (Pair V × AuxFace (n+3) (Fin (n+3)))

theorem pair_eq_of_fresh_mem {p q : Pair V} {l : Fin (n+1)}
    {s : AuxFace (n+3) (Fin (n+3))}
    (h : Sum.inr (p, l) ∈ (mapAuxFace (edgeEmbedding q) s).val) : p = q := by
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  revert hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · intro hi
    simp [edgeEmbedding, edgeTuple] at hi
  · intro hi
    simp [edgeEmbedding, edgeTuple] at hi
  · intro hi
    exact (congrArg Prod.fst (Sum.inr.inj hi)).symm

/-- The old auxiliary faces and the private faces of distinct attachments
occupy genuinely distinct coordinates in the full enlarged sample. -/
def usedFaceEmbedding : UsedFace n V ↪ AuxFace (n+3) (Vertex n V) where
  toFun s := s.elim (mapAuxFace oldEmbedding) (fun a => mapAuxFace (edgeEmbedding a.1) a.2.val)
  inj' := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (mapAuxFace_injective oldEmbedding hab)
      | inr b =>
        change mapAuxFace oldEmbedding a = mapAuxFace (edgeEmbedding b.1) b.2.val at hab
        obtain ⟨l, hl⟩ := exists_fresh_of_ne_firstPairFace b.2.val b.2.property
        have hm : Sum.inr (b.1, l) ∈ (mapAuxFace (edgeEmbedding b.1) b.2.val).val :=
          Finset.mem_map.mpr ⟨l.succ.succ, hl, rfl⟩
        rw [← hab] at hm
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
        exact (Sum.inl_ne_inr hv).elim
    | inr a =>
      cases b with
      | inl b =>
        change mapAuxFace (edgeEmbedding a.1) a.2.val = mapAuxFace oldEmbedding b at hab
        obtain ⟨l, hl⟩ := exists_fresh_of_ne_firstPairFace a.2.val a.2.property
        have hm : Sum.inr (a.1, l) ∈ (mapAuxFace (edgeEmbedding a.1) a.2.val).val :=
          Finset.mem_map.mpr ⟨l.succ.succ, hl, rfl⟩
        rw [hab] at hm
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
        exact (Sum.inl_ne_inr hv).elim
      | inr b =>
        change mapAuxFace (edgeEmbedding a.1) a.2.val = mapAuxFace (edgeEmbedding b.1) b.2.val at hab
        obtain ⟨l, hl⟩ := exists_fresh_of_ne_firstPairFace a.2.val a.2.property
        have hm : Sum.inr (a.1, l) ∈ (mapAuxFace (edgeEmbedding a.1) a.2.val).val :=
          Finset.mem_map.mpr ⟨l.succ.succ, hl, rfl⟩
        rw [hab] at hm
        have hp : a.1 = b.1 := pair_eq_of_fresh_mem hm
        rcases a with ⟨p, a⟩
        rcases b with ⟨q, b⟩
        dsimp at hp
        subst q
        exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext (mapAuxFace_injective (edgeEmbedding p) hab)))

def usedFaceToBlock : UsedFace n V ↪ BlockFace n V :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    (Function.Embedding.prodMap (Function.Embedding.refl _) (Function.Embedding.subtype _))

def faceSelector : AuxFace (n+3) (Vertex n V) ↪
    BlockFace n V ⊕ AuxFace (n+3) (Vertex n V) :=
  completionSelector usedFaceEmbedding usedFaceToBlock

theorem faceSelector_old (s : AuxFace (n+3) V) :
    faceSelector (mapAuxFace oldEmbedding s) = Sum.inl (Sum.inl s) :=
  completionSelector_apply_image usedFaceEmbedding usedFaceToBlock (Sum.inl s)

theorem faceSelector_private (p : Pair V) (s : PrivateFace n) :
    faceSelector (mapAuxFace (edgeEmbedding p) s.val) = Sum.inl (Sum.inr (p, s.val)) :=
  completionSelector_apply_image usedFaceEmbedding usedFaceToBlock (Sum.inr (p, s))

theorem faceSelector_pair (p : Pair V) :
    faceSelector (mapAuxFace (edgeEmbedding (n := n) p) (firstPairFace n)) =
      Sum.inl (Sum.inl (pairFace p)) := by
  rw [map_firstPairFace, faceSelector_old]

end SingletonTransfer.Structure.Hypergraphon.PairAttachment
