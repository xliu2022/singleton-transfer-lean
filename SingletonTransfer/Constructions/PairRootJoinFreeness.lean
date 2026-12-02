module

public import SingletonTransfer.Constructions.DirectedJoinSupportedData
public import SingletonTransfer.Hypergraph.PairRootWeakTransport
public import SingletonTransfer.Hypergraph.FaceEmbeddings

/-! Large actual join data parts avoid every graph outside the original pair-label class. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedJoin

open Palette

universe u v w z
variable {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]
  {W : Type w} [LinearOrder W] {V : Type z} [Fintype V] [Nonempty V]

theorem free_face_of_pairRootDichotomy (F : ∀ i, KGraph 3 (C i))
    (H : KGraph 3 W) {q : ℕ} (hlabels : KGraph.pairRootDichotomy F H q)
    (P : Palette 3 V) (t : ℕ) (hfree : FreeFamily (FaceFamily.palette F) P)
    (hsize : ∀ i, (Fintype.card (C i)).choose 2 ≤ Fintype.card V) :
    (relation P q t).Free H.facePalette := by
  classical
  rintro ⟨e⟩
  let part := partition (FaceFamily.palette F) P q t hfree
  let ρ := part.color ∘ e
  rcases hlabels ρ with ⟨a,ha,r,hr⟩ | ⟨i,f,hf⟩
  · apply part.independent r (e ∘ KGraph.faceTuple a (H.uniform a ha))
      (e.map_tuple _ (KGraph.faceTuple_mem_facePalette H a ha))
    intro j
    exact hr _ (KGraph.faceTuple_subset a (H.uniform a ha) j)
  · let o : LinearOrder (C i) := LinearOrder.lift' f f.injective
    let : LinearOrder (C i) := o
    let g : Embedding (F i).facePalette (relation P q t) :=
      e.comp (f.facePaletteEmbedding (fun _ _ hxy => hxy))
    have hdata : ∀ c ∈ (F i).facePalette.tupleSupport, color (g c) = none := by
      intro c hc
      obtain ⟨x,hx,j,rfl⟩ := ((F i).facePalette.mem_tupleSupport c).mp hc
      obtain ⟨a,rfl⟩ := KGraph.mem_facePalette.mp hx
      exact hf a.val a.property _ (KGraph.faceTuple_subset a.val ((F i).uniform _ a.property) j)
    have hc : Fintype.card (Face 2 (C i)) ≤ Fintype.card V := by
      rw [Face.card]
      exact hsize i
    obtain ⟨g'⟩ := exists_data_embedding (F i).facePalette P g hdata hc
    obtain ⟨j,hj⟩ := FaceFamily.exists_index_of_embedding F i g'
    exact hfree j hj

end SingletonTransfer.DirectedJoin
