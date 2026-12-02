module

public import SingletonTransfer.Palette.Blowup
public import SingletonTransfer.Palette.CopyCounts

/-! Actual embeddings and full transversals of directed blowups. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

universe u v w
variable {k L : ℕ} {V : Type u} {W : Type v} {U : Type w} [Fintype V]

def blowupSection (P : Palette k V) (l : Fin L) : Embedding P (P.blowup L) where
  toFun v := (v,l)
  injective := fun _ _ h => congrArg Prod.fst h
  map_tuple := fun _ ht => mem_blowup.mpr ht

def Hom.liftEmbedding {P : Palette k U} {Q : Palette k V} (f : Hom P Q)
    (label : U ↪ Fin L) : Embedding P (Q.blowup L) where
  toFun x := (f x,label x)
  injective := fun _ _ h => label.injective (congrArg Prod.snd h)
  map_tuple := fun t ht => mem_blowup.mpr (f.map_tuple t ht)

theorem Hom.nonempty_embedding_blowup [Fintype U]
    {P : Palette k U} {Q : Palette k V} (f : Hom P Q)
    (hL : Fintype.card U ≤ L) : Nonempty (Embedding P (Q.blowup L)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hL : Fintype.card U ≤ Fintype.card (Fin L))
  exact ⟨f.liftEmbedding e⟩

theorem exists_transversal_of_mem_blowup (P : Palette k V) (hP : P.Rainbow)
    (hL : 0 < L) {t : Fin k → V × Fin L} (ht : t ∈ (P.blowup L).tuples) :
    ∃ a : V → Fin L, ∀ i, a (t i).1 = (t i).2 := by
  classical
  have hinj : Function.Injective (Prod.fst ∘ t) := hP _ (mem_blowup.mp ht)
  refine ⟨Function.extend (Prod.fst ∘ t) (fun i => (t i).2) (fun _ => ⟨0,hL⟩),?_⟩
  intro i
  exact hinj.extend_apply _ _ i

def blowupHomOfTransversals (P : Palette k V) (Q : Palette k W) (hP : P.Rainbow)
    (hL : 0 < L) (f : V × Fin L → W)
    (htrans : ∀ a : V → Fin L, ∀ t ∈ P.tuples,
      (fun i => f (t i,a (t i))) ∈ Q.tuples) : Hom (P.blowup L) Q where
  toFun := f
  map_tuple := by
    intro t ht
    obtain ⟨a,ha⟩ := exists_transversal_of_mem_blowup P hP hL ht
    have h := htrans a (Prod.fst ∘ t) (mem_blowup.mp ht)
    convert h using 1
    funext i
    simp only [Function.comp_def,ha,Prod.mk.eta]

def blowupEmbeddingOfTransversals (P : Palette k V) (Q : Palette k W) (hP : P.Rainbow)
    (hL : 0 < L) (f : V × Fin L → W) (hf : Function.Injective f)
    (htrans : ∀ a : V → Fin L, ∀ t ∈ P.tuples,
      (fun i => f (t i,a (t i))) ∈ Q.tuples) : Embedding (P.blowup L) Q :=
  ⟨f,hf,(blowupHomOfTransversals P Q hP hL f htrans).map_tuple⟩

end SingletonTransfer.Palette
