module

public import SingletonTransfer.Hypergraph.FaceLabelWitnesses
public import SingletonTransfer.Palette.FaceFamily
public import SingletonTransfer.Constructions.DirectedJoinPartition

/-! Independent root classes on faces, retaining all non-edge faces and all isolated vertices. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z
variable {k q : ℕ} {V : Type u} {W : Type v}

def MonochromaticRoot (H : KGraph k V) (ρ : Face (k-1) V → Option (Fin q)) : Prop :=
  ∃ e ∈ H.edges, ∃ r : Fin q, ∀ s : Face (k-1) V, s.val ⊆ e → ρ s = some r

def AllFaceDataCopy [DecidableEq W] (F : KGraph k V) (H : KGraph k W)
    (ρ : Face (k-1) W → Option (Fin q)) : Prop :=
  ∃ f : Embedding F H, ∀ s : Face (k-1) V, ρ (Face.map ⟨f,f.injective⟩ s) = none

theorem AllFaceDataCopy.allStar [DecidableEq W] {F : KGraph k V} {H : KGraph k W}
    {ρ : Face (k-1) W → Option (Fin q)} (h : AllFaceDataCopy F H ρ) : AllStarCopy F H ρ := by
  obtain ⟨f,hf⟩ := h
  exact allStarCopy_of_all_faces f hf

variable {ι : Type w} {C : ι → Type z}

def fullPairRootDichotomy [DecidableEq W] (F : ∀ i, KGraph k (C i))
    (H : KGraph k W) (q : ℕ) : Prop :=
  ∀ ρ : Face (k-1) W → Option (Fin q),
    MonochromaticRoot H ρ ∨ ∃ i, AllFaceDataCopy (F i) H ρ

def pairRootDichotomy [DecidableEq W] (F : ∀ i, KGraph k (C i))
    (H : KGraph k W) (q : ℕ) : Prop :=
  ∀ ρ : Face (k-1) W → Option (Fin q),
    MonochromaticRoot H ρ ∨ ∃ i, AllStarCopy (F i) H ρ

theorem fullPairRootDichotomy.to_pairRootDichotomy [DecidableEq W]
    {F : ∀ i, KGraph k (C i)} {H : KGraph k W} (h : fullPairRootDichotomy F H q) :
    pairRootDichotomy F H q := by
  intro ρ
  rcases h ρ with hm | ⟨i,hi⟩
  · exact Or.inl hm
  · exact Or.inr ⟨i,hi.allStar⟩

theorem fullPairRootDichotomy.edges_nonempty [DecidableEq W]
    {F : ∀ i, KGraph k (C i)} {H : KGraph k W}
    (h : fullPairRootDichotomy F H q) (hF : ∀ i, (F i).edges.Nonempty) : H.edges.Nonempty := by
  rcases h (fun _ => none) with ⟨e,he,_⟩ | ⟨i,hi⟩
  · exact ⟨e,he⟩
  · exact hi.allStar.edges_nonempty (hF i)

end SingletonTransfer.KGraph
