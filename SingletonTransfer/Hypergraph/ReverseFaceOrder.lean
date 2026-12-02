module

public import SingletonTransfer.Palette.ShadowFaceFamily
public import SingletonTransfer.Palette.PositionPermutation
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Reversing the vertex order interchanges vertex-deletion coordinates
with the manuscript's (ij,ik,jk) coordinates. The maps are actual bijections
on faces and restrict to the actual edge shadows. -/

@[expose] public section

namespace SingletonTransfer

namespace Face

theorem map_reverse_reverse {d n : ℕ} (s : Face d (Fin n)) :
    map Fin.revPerm.toEmbedding (map Fin.revPerm.toEmbedding s) = s := by
  rw [map_comp]
  have he : Fin.revPerm.toEmbedding.trans Fin.revPerm.toEmbedding =
      Function.Embedding.refl (Fin n) := by
    ext x
    simp
  rw [he,map_refl]

end Face

namespace KGraph

universe u₁ u₂ u₃

def manuscriptPairTuple {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    Fin 3 → Face 2 (Fin n) :=
  ![⟨{a,b},Finset.card_pair hab.ne⟩,
    ⟨{a,c},Finset.card_pair (hab.trans hbc).ne⟩,⟨{b,c},Finset.card_pair hbc.ne⟩]

theorem faceTuple_reverse_three {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    faceTuple {a,b,c} (Finset.card_triple_eq_three_iff.mpr
      ⟨hab.ne,(hab.trans hbc).ne,hbc.ne⟩) ∘ Fin.rev = manuscriptPairTuple a b c hab hbc := by
  let f : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono ![a,b,c] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals first | exact hab | exact hbc | exact hab.trans hbc)
  have he : ({a,b,c} : Finset (Fin n)).orderEmbOfFin
      (Finset.card_triple_eq_three_iff.mpr ⟨hab.ne,(hab.trans hbc).ne,hbc.ne⟩) = f := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    change ![a,b,c] i ∈ ({a,b,c} : Finset (Fin n))
    fin_cases i <;> simp
  funext i
  apply Subtype.ext
  simp only [Function.comp_apply,faceTuple_val]
  rw [he]
  have hf (j : Fin 3) : f j = ![a,b,c] j := rfl
  rw [hf]
  have hab' := hab.ne
  have hac' := (hab.trans hbc).ne
  have hbc' := hbc.ne
  fin_cases i <;> ext x <;> simp [manuscriptPairTuple,Finset.mem_erase] <;> aesop

theorem orderEmbOfFin_reverse {k n : ℕ} (e : Finset (Fin n)) (he : e.card = k)
    (i : Fin k) :
    (e.image Fin.rev).orderEmbOfFin (by rw [Finset.card_image_of_injective _ Fin.rev_injective,he]) i =
      Fin.rev (e.orderEmbOfFin he (Fin.rev i)) := by
  let g : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun j => Fin.rev (e.orderEmbOfFin he (Fin.rev j))) (by
      intro a b hab
      exact Fin.rev_lt_rev.mpr ((e.orderEmbOfFin he).strictMono (Fin.rev_lt_rev.mpr hab)))
  have hg : g = (e.image Fin.rev).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ Fin.rev_injective,he]) := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact Finset.mem_image.mpr ⟨_,e.orderEmbOfFin_mem he (Fin.rev j),rfl⟩
  exact (congrArg (fun f : Fin k ↪o Fin n => f i) hg).symm

theorem faceTuple_reverse {k n : ℕ} (e : Finset (Fin n)) (he : e.card = k)
    (i : Fin k) :
    faceTuple (e.image Fin.rev) (by rw [Finset.card_image_of_injective _ Fin.rev_injective,he]) i =
      Face.map Fin.revPerm.toEmbedding (faceTuple e he (Fin.rev i)) := by
  apply Subtype.ext
  simp only [faceTuple_val,Face.map_val,Finset.map_eq_image,Equiv.coe_toEmbedding]
  change (e.image Fin.rev).erase ((e.image Fin.rev).orderEmbOfFin _ i) =
    (e.erase (e.orderEmbOfFin he (Fin.rev i))).image Fin.rev
  rw [orderEmbOfFin_reverse e he i,Finset.image_erase Fin.rev_injective]

theorem relabel_trans {k : ℕ} {V : Type u₁} {W : Type u₂} {U : Type u₃}
    [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (F : KGraph k V) (e : V ≃ W) (f : W ≃ U) :
    (F.relabel e).relabel f = F.relabel (e.trans f) := by
  apply KGraph.ext
  simp only [relabel,Finset.image_image,Equiv.coe_trans,Function.comp_def]

theorem relabel_reverse_reverse {k n : ℕ} (F : KGraph k (Fin n)) :
    (F.relabel Fin.revPerm).relabel Fin.revPerm = F := by
  apply KGraph.ext
  simp only [relabel,Finset.image_image,Function.comp_def,Fin.revPerm_apply,Fin.rev_rev,
    Finset.image_id']

def reverseFaceEmbedding {k n : ℕ} (F : KGraph k (Fin n)) :
    Palette.Embedding (F.facePalette.permutePositions Fin.revPerm)
      (F.relabel Fin.revPerm).facePalette where
  toFun := Face.map Fin.revPerm.toEmbedding
  injective := (Face.map Fin.revPerm.toEmbedding).injective
  map_tuple := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨e,rfl⟩ := mem_facePalette.mp hs
    apply mem_facePalette.mpr
    refine ⟨⟨e.val.image Fin.revPerm,(F.relabelEmbedding Fin.revPerm).map_edge _ e.property⟩,?_⟩
    funext i
    exact faceTuple_reverse e.val (F.uniform _ e.property) i

def reverseFaceInverseEmbedding {k n : ℕ} (F : KGraph k (Fin n)) :
    Palette.Embedding (F.relabel Fin.revPerm).facePalette
      (F.facePalette.permutePositions Fin.revPerm) where
  toFun := Face.map Fin.revPerm.toEmbedding
  injective := (Face.map Fin.revPerm.toEmbedding).injective
  map_tuple := by
    intro t ht
    obtain ⟨⟨e,he⟩,rfl⟩ := mem_facePalette.mp ht
    obtain ⟨s,hs,hse⟩ := Finset.mem_image.mp he
    subst e
    apply (Palette.mem_permutePositions _ _ _).mpr
    have hh : Face.map Fin.revPerm.toEmbedding ∘
        faceTuple (s.image Fin.revPerm) ((F.relabel Fin.revPerm).uniform _ he) ∘
        Fin.revPerm.symm = faceTuple s (F.uniform _ hs) := by
      funext i
      change Face.map Fin.revPerm.toEmbedding
        (faceTuple (s.image Fin.rev) _ (Fin.rev i)) = faceTuple s _ i
      rw [faceTuple_reverse s (F.uniform _ hs),Fin.rev_rev,Face.map_reverse_reverse]
    rw [Function.comp_assoc,hh]
    exact faceTuple_mem_facePalette F s hs

end KGraph

namespace Palette.Embedding

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

def finiteSupport {P : Palette k V} {Q : Palette k W} (f : Embedding P Q) :
    Embedding P.finiteSupportPalette Q.finiteSupportPalette where
  toFun x := ⟨f x, by
    obtain ⟨t,ht,i,hi⟩ := (P.mem_finiteTupleSupport _).mp x.property
    exact (Q.mem_finiteTupleSupport _).mpr ⟨f ∘ t,f.map_tuple t ht,i,congrArg f hi⟩⟩
  injective := by
    intro x y h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  map_tuple := by
    intro t ht
    apply (Q.mem_finiteSupportPalette _).mpr
    exact f.map_tuple _ ((P.mem_finiteSupportPalette _).mp ht)

end Palette.Embedding

end SingletonTransfer
