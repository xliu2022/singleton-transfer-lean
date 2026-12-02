module

public import SingletonTransfer.Hypergraph.FaceRealization
public import SingletonTransfer.Hypergraph.FaceLabelWitnesses
public import SingletonTransfer.Palette.FaceObstruction
public import SingletonTransfer.Palette.FaceTemplate
public import SingletonTransfer.Ramsey.CanonicalFaces
public import SingletonTransfer.Theorems.FaceRootObstruction

/-!
# Realizing a palette obstruction by a finite hypergraph

The finite template records every allowed tuple and every face-coloured
ordered input graph. A proved finite Ramsey extension makes every new face
label a function of its original palette colour on one copy of that template.
Completing the partial colouring gives the actual finite hypergraph.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w

variable {k q : ℕ} {ι : Type u} {V : ι → Type v} {C : Type w}
  [Fintype ι] [∀ i, Fintype (V i)] [Fintype C] [DecidableEq C]

/-- An actual finite face-coloured graph realizes the root-label obstruction.
The all-star alternative embeds every vertex of an original input graph. -/
theorem exists_face_realization (F : ∀ i, KGraph k (V i)) (P : Palette k C)
    (hk : 2 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
    (hP : ∀ T : FinitePalette k, RootClass (FaceFamily.palette F) q T.palette →
      ¬ Nonempty (Hom P T.palette)) :
    ∃ n : ℕ, ∃ ψ : Face (k - 1) (Fin n) → C,
      (P.graphOfFaceColours ψ).edges.Nonempty ∧
      ∀ η : Face (k - 1) (Fin n) → Option (Fin q),
        KGraph.RepeatedRoot (P.graphOfFaceColours ψ) η ∨
          ∃ i, KGraph.AllStarCopy (F i) (P.graphOfFaceColours ψ) η := by
  classical
  obtain ⟨t₀, _⟩ := tuples_nonempty_of_face_root_obstruction F P hF hP
  let c₀ : C := t₀ ⟨0, by omega⟩
  let G : ∀ j : FaceFamily.Index F,
      KGraph k (Fin (Fintype.card (V j.1))) :=
    fun j => (F j.1).relabel j.2
  obtain ⟨b, B, _, htuples, hgraphs⟩ := FaceTemplate.exists_template G P hk
  obtain ⟨n, D, hD⟩ := Ramsey.exists_canonical_faces B (Option (Fin q))
  let ψ : Face (k - 1) (Fin n) → C := fun s => (D s).getD c₀
  let H := P.graphOfFaceColours ψ
  have hlabels (η : Face (k - 1) (Fin n) → Option (Fin q)) :
      KGraph.RepeatedRoot H η ∨ ∃ i, KGraph.AllStarCopy (F i) H η := by
    obtain ⟨f, hf, ρ, hρ⟩ := hD η
    have hcomplete (s : Face (k - 1) (Fin b)) (c : C) (hs : B s = some c) :
        ψ (Face.map f.toEmbedding s) = c := by
      change (D (Face.map f.toEmbedding s)).getD c₀ = c
      rw [hf, hs]
      rfl
    rcases rootLabelling_forbidden_obstruction (FaceFamily.palette F) P hP ρ with
      ⟨t, ht, i, j, r, hij, hi, hj⟩ | ⟨j, ⟨g⟩⟩
    · left
      obtain ⟨a, ha⟩ := htuples t ht
      have hcomp (s : Face (k - 1) (Fin k)) :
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
      apply KGraph.repeatedRoot_of_orderEmbedding H η (a.trans f) hedge hij
      · rw [hcomp]
        exact (hρ _ _ (ha i)).trans hi
      · rw [hcomp]
        exact (hρ _ _ (ha j)).trans hj
    · right
      let χ : KGraph.FaceColouring (G j) P :=
        (P.induceHom (rootDataColors ρ)).comp g
      obtain ⟨a, ha⟩ := hgraphs j χ
      have hcomp (s : Face (k - 1) (Fin (Fintype.card (V j.1)))) :
          Face.map (a.trans f).toEmbedding s =
            Face.map f.toEmbedding (Face.map a.toEmbedding s) :=
        (Face.map_comp a.toEmbedding f.toEmbedding s).symm
      have hcol (s : Face (k - 1) (Fin (Fintype.card (V j.1)))) :
          ψ (Face.map (a.trans f).toEmbedding s) = χ s := by
        rw [hcomp]
        exact hcomplete _ _ (ha s)
      let e : KGraph.Embedding (G j) H :=
        χ.embedding_graphOfFaceColours ψ (a.trans f) hcol
      have hstar : KGraph.AllStarCopy (G j) H η := by
        apply KGraph.allStarCopy_of_all_faces e
        intro s
        change η (Face.map (a.trans f).toEmbedding s) = none
        rw [hcomp, hρ _ _ (ha s)]
        exact (mem_rootDataColors ρ (g s).val).mp (g s).property
      exact ⟨j.1, hstar.of_relabel j.2⟩
  exact ⟨n, ψ, KGraph.edges_nonempty_of_rootFace_dichotomy F H hF hlabels, hlabels⟩

/-- Face-colouring realization, including exclusion of every finite target
in the root class in every order of the constructed graph's full vertex set. -/
theorem exists_face_compiler (F : ∀ i, KGraph k (V i)) (P : Palette k C)
    (hk : 2 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
    (hP : ∀ T : FinitePalette k, RootClass (FaceFamily.palette F) q T.palette →
      ¬ Nonempty (Hom P T.palette)) :
    ∃ n : ℕ, ∃ H : KGraph k (Fin n),
      H.edges.Nonempty ∧ Nonempty (KGraph.FaceColouring H P) ∧
      (∀ η : Face (k - 1) (Fin n) → Option (Fin q),
        KGraph.RepeatedRoot H η ∨ ∃ i, KGraph.AllStarCopy (F i) H η) ∧
      ∀ T : FinitePalette k, RootClass (FaceFamily.palette F) q T.palette →
        ∀ o : LinearOrder (Fin n), letI : LinearOrder (Fin n) := o
          ¬ Nonempty (KGraph.FaceColouring H T.palette) := by
  obtain ⟨n, ψ, hedge, hlabels⟩ := exists_face_realization F P hk hF hP
  refine ⟨n, P.graphOfFaceColours ψ, hedge,
    ⟨P.graphOfFaceColours_colouring ψ⟩, hlabels, ?_⟩
  intro T hT
  exact KGraph.not_faceColouring_any_order_of_rootFace_dichotomy
    F (P.graphOfFaceColours ψ) (by omega) hF hlabels hT

end SingletonTransfer.Palette
