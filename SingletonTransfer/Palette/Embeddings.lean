module

public import SingletonTransfer.Palette.Induced

/-! Actual injective, position-preserving copies of finite directed relations. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}

structure Embedding (P : Palette k V) (Q : Palette k W) where
  toFun : V → W
  injective : Function.Injective toFun
  map_tuple : ∀ t ∈ P.tuples, (toFun ∘ t) ∈ Q.tuples

instance {P : Palette k V} {Q : Palette k W} :
    CoeFun (Embedding P Q) (fun _ => V → W) := ⟨Embedding.toFun⟩

namespace Embedding

def toHom {P : Palette k V} {Q : Palette k W} (f : Embedding P Q) : Hom P Q :=
  ⟨f, f.map_tuple⟩

def refl (P : Palette k V) : Embedding P P := ⟨id, Function.injective_id, fun _ h => h⟩

def comp {P : Palette k V} {Q : Palette k W} {R : Palette k U}
    (g : Embedding Q R) (f : Embedding P Q) : Embedding P R :=
  ⟨g ∘ f, g.injective.comp f.injective, fun t ht => g.map_tuple _ (f.map_tuple t ht)⟩

noncomputable def toInduce {P : Palette k V} {Q : Palette k W}
    (f : Embedding P Q) (A : Finset W) (hA : ∀ v, f v ∈ A) : Embedding P (Q.induce A) where
  toFun v := ⟨f v,hA v⟩
  injective := fun _ _ h => f.injective (congrArg Subtype.val h)
  map_tuple := fun t ht => mem_induce.mpr (f.map_tuple t ht)

end Embedding

/-- Host-first injective freeness, retaining all source isolates. -/
def Free (Q : Palette k W) (P : Palette k V) : Prop := ¬ Nonempty (Embedding P Q)

def FreeFamily {ι : Type z} {C : ι → Type u}
    (F : ∀ i, Palette k (C i)) (Q : Palette k W) : Prop := ∀ i, Q.Free (F i)

theorem Free.of_embedding {P : Palette k V} {Q : Palette k W} {R : Palette k U}
    (h : R.Free P) (f : Embedding Q R) : Q.Free P := by
  rintro ⟨g⟩
  exact h ⟨f.comp g⟩

noncomputable def induceEmbedding (P : Palette k V) (A : Finset V) :
    Embedding (P.induce A) P :=
  ⟨Subtype.val, Subtype.val_injective, fun _ h => mem_induce.mp h⟩

noncomputable def imageEquivEmbedding [DecidableEq W] (P : Palette k V) (e : V ≃ W) :
    Embedding P (P.image e) :=
  ⟨e, e.injective, fun t ht => mem_image.mpr ⟨t,ht,rfl⟩⟩

noncomputable def imageEquivInverseEmbedding [DecidableEq W] (P : Palette k V) (e : V ≃ W) :
    Embedding (P.image e) P :=
  ⟨e.symm, e.symm.injective, (imageEquivBack P e).map_tuple⟩

theorem empty_free {P : Palette k V} (hP : P.tuples.Nonempty) (W : Type w) :
    (empty k W).Free P := by
  rintro ⟨f⟩
  obtain ⟨t,ht⟩ := hP
  exact Finset.notMem_empty _ (f.map_tuple t ht)

end SingletonTransfer.Palette
