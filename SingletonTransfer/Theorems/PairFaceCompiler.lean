module

public import SingletonTransfer.Hypergraph.FaceRealization
public import SingletonTransfer.Hypergraph.PairRootTransport
public import SingletonTransfer.Hypergraph.MonochromaticFaceTuple
public import SingletonTransfer.Palette.JoinLabelObstruction
public import SingletonTransfer.Palette.FaceTemplate
public import SingletonTransfer.Ramsey.CanonicalFaces

/-! Actual finite face realization for independent-root directed join obstructions. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k q : ℕ} {ι : Type u} {V : ι → Type v} {C : Type w}
  [Fintype ι] [∀ i, Fintype (V i)] [Fintype C] [DecidableEq C]

theorem exists_pair_face_realization (F : ∀ i, KGraph k (V i)) (P : Palette k C)
    (hk : 2 ≤ k) (hF : ∀ i, (F i).edges.Nonempty) (hT : P.tuples.Nonempty)
    (hout : ¬ Nonempty (JoinPartition (FaceFamily.palette F) P (Fin q))) :
    ∃ n : ℕ, ∃ ψ : Face (k-1) (Fin n) → C,
      (P.graphOfFaceColours ψ).edges.Nonempty ∧
      KGraph.fullPairRootDichotomy F (P.graphOfFaceColours ψ) q := by
  classical
  obtain ⟨t₀,_⟩ := hT
  let c₀ : C := t₀ ⟨0,by omega⟩
  let G : ∀ j : FaceFamily.Index F, KGraph k (Fin (Fintype.card (V j.1))) :=
    fun j => (F j.1).relabel j.2
  obtain ⟨b,B,_,htuples,hgraphs⟩ := FaceTemplate.exists_template G P hk
  obtain ⟨n,D,hD⟩ := Ramsey.exists_canonical_faces B (Option (Fin q))
  let ψ : Face (k-1) (Fin n) → C := fun s => (D s).getD c₀
  let H := P.graphOfFaceColours ψ
  have hlabels : KGraph.fullPairRootDichotomy F H q := by
    intro η
    obtain ⟨f,hf,ρ,hρ⟩ := hD η
    have hcomplete (s : Face (k-1) (Fin b)) (c : C) (hs : B s = some c) :
        ψ (Face.map f.toEmbedding s) = c := by
      change (D (Face.map f.toEmbedding s)).getD c₀ = c
      rw [hf,hs]
      rfl
    rcases joinLabel_obstruction (FaceFamily.palette F) P hout ρ with
      ⟨r,t,ht,hr⟩ | ⟨j,g,hg⟩
    · left
      obtain ⟨a,ha⟩ := htuples t ht
      have hcomp (s : Face (k-1) (Fin k)) :
          Face.map (a.trans f).toEmbedding s =
            Face.map f.toEmbedding (Face.map a.toEmbedding s) :=
        (Face.map_comp a.toEmbedding f.toEmbedding s).symm
      have hcol (l : Fin k) :
          ψ (Face.map (a.trans f).toEmbedding
            (KGraph.faceTuple Finset.univ (by simp) l)) = t l := by
        rw [hcomp]
        exact hcomplete _ _ (ha l)
      have hedge : Finset.univ.map (a.trans f).toEmbedding ∈ H.edges :=
        generated_edge_of_tuple P ψ (a.trans f) t ht hcol
      apply KGraph.monochromaticRoot_of_orderEmbedding H η (by omega) (a.trans f) hedge
      intro l
      rw [hcomp]
      exact (hρ _ _ (ha l)).trans (hr l)
    · right
      let χ : KGraph.FaceColouring (G j) P := g.toHom
      obtain ⟨a,ha⟩ := hgraphs j χ
      have hcomp (s : Face (k-1) (Fin (Fintype.card (V j.1)))) :
          Face.map (a.trans f).toEmbedding s =
            Face.map f.toEmbedding (Face.map a.toEmbedding s) :=
        (Face.map_comp a.toEmbedding f.toEmbedding s).symm
      have hcol (s : Face (k-1) (Fin (Fintype.card (V j.1)))) :
          ψ (Face.map (a.trans f).toEmbedding s) = χ s := by
        rw [hcomp]
        exact hcomplete _ _ (ha s)
      let e : KGraph.Embedding (G j) H :=
        χ.embedding_graphOfFaceColours ψ (a.trans f) hcol
      have hdata : KGraph.AllFaceDataCopy (G j) H η := by
        refine ⟨e,?_⟩
        intro s
        change η (Face.map (a.trans f).toEmbedding s) = none
        rw [hcomp,hρ _ _ (ha s)]
        exact hg s
      exact ⟨j.1,hdata.of_relabel j.2⟩
  exact ⟨n,ψ,hlabels.edges_nonempty hF,hlabels⟩

theorem exists_pair_face_compiler (F : ∀ i, KGraph k (V i)) (P : Palette k C)
    (hk : 2 ≤ k) (hF : ∀ i, (F i).edges.Nonempty) (hT : P.tuples.Nonempty)
    (hout : ¬ Nonempty (JoinPartition (FaceFamily.palette F) P (Fin q))) :
    ∃ n : ℕ, ∃ H : KGraph k (Fin n), H.edges.Nonempty ∧
      Nonempty (KGraph.FaceColouring H P) ∧ KGraph.fullPairRootDichotomy F H q := by
  obtain ⟨n,ψ,hH,hlabels⟩ := exists_pair_face_realization F P hk hF hT hout
  exact ⟨n,P.graphOfFaceColours ψ,hH,⟨P.graphOfFaceColours_colouring ψ⟩,hlabels⟩

end SingletonTransfer.Palette
