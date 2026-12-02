module

public import SingletonTransfer.Palette.TupleSupport
public import SingletonTransfer.Palette.Embeddings
public import Mathlib.Data.Fintype.Sum

/-! Extend an actual embedding on all used colors while retaining every isolated source color. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset

universe u v
variable {C : Type u} {D : Type v} [Fintype C] [Fintype D] [Nonempty D]

theorem exists_embedding_extending (S : Finset C) (f : S ↪ D)
    (hcard : Fintype.card C ≤ Fintype.card D) :
    ∃ g : C ↪ D, ∀ v : S, g v.val = f v := by
  classical
  let a : D := Classical.choice inferInstance
  let f₀ : C → D := fun x => if hx : x ∈ S then f ⟨x,hx⟩ else a
  have hsmall : (S.image f₀).card ≤ Fintype.card C := card_image_le.trans (card_le_univ S)
  obtain ⟨T,hT,hTc⟩ := Finset.exists_superset_card_eq hsmall hcard
  have hinj : Set.InjOn f₀ S := by
    intro x hx y hy heq
    change x ∈ S at hx
    change y ∈ S at hy
    have hf : (⟨x,hx⟩ : S) = ⟨y,hy⟩ := f.injective (by
      simpa only [f₀,hx,hy,dite_true] using heq)
    exact congrArg Subtype.val hf
  obtain ⟨e,he⟩ := Finset.exists_equiv_extend_of_card_eq hTc.symm hT hinj
  let g : C ↪ D := ⟨fun x => (e x).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨g,?_⟩
  intro v
  have hh := he v.val v.property
  change (e v.val).val = f v
  simpa only [f₀,v.property,dite_true] using hh

theorem exists_embedding_of_supported_embedding {k : ℕ} (A : Palette k C) (P : Palette k D)
    (e : Embedding (A.induce A.tupleSupport) P)
    (hcard : Fintype.card C ≤ Fintype.card D) : Nonempty (Embedding A P) := by
  classical
  obtain ⟨g,hg⟩ := exists_embedding_extending A.tupleSupport ⟨e,e.injective⟩ hcard
  refine ⟨⟨g,g.injective,?_⟩⟩
  intro t ht
  let s : Fin k → A.tupleSupport := fun j => ⟨t j,A.tuple_mem_support ht j⟩
  have hs : s ∈ (A.induce A.tupleSupport).tuples := mem_induce.mpr ht
  have he := e.map_tuple s hs
  have heq : g ∘ t = e ∘ s := funext fun j => hg (s j)
  rw [heq]
  exact he

end SingletonTransfer.Palette
