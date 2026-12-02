module

public import SingletonTransfer.Regularity.StrongTypedEmbedding
public import SingletonTransfer.Regularity.TypeMapRegularity
public import SingletonTransfer.Regularity.CompleteComplexFaces
public import SingletonTransfer.Reduced.Basic

/-!
# Lifting actual reduced embeddings through coherent regular complexes

A global choice of reduced face labels determines one actual relation
system on the cluster indices. Its lower relations are regular, and each
selected reduced edge certifies a regular dense top relation consisting
of original host edges. Pulling that same system back along a reduced
embedding gives an actual host embedding, retaining isolated vertices.

The top tolerance is chosen before the lower densities. No embedding-lift
oracle is an input: the lift is constructed by the strong counting theorem.
Construction of the coherent regular relation systems is separate.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

/-- Pulling an actual assignment along its index map preserves the
unordered host edge, including for globally repeated index types. -/
theorem typedLocalEdge_pull {J : Type u} {I : Type v} [DecidableEq I]
    {V : I → Type w} [DecidableEq (Sigma V)] (f : J → I) (X : Finset J)
    (a : LocalVertices V (X.image f)) :
    typedLocalEdge f (pull f X a) = toEdge a := by
  ext z
  simp only [typedLocalEdge, toEdge, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨f j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp i.property
    refine ⟨⟨j, hj⟩, ?_⟩
    cases i with
    | mk i hi =>
      dsimp at he ⊢
      subst i
      rfl

variable {J : Type u} [Fintype J] [LinearOrder J] {k : ℕ}

/-- Uniform strong lifting for an actual coherent system indexed by the
chosen reduced labels. Top regularity is needed only on selected reduced
tuples. The same original host supplies all top edges. -/
theorem exists_top_tolerance_for_reduced_embedding_lift
    (F : KGraph k J) (hk : 0 < k) {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ dlow : ℕ → ℝ,
      (∀ j, 0 < j → j < k → dlow j ∈ Set.Ioc (0 : ℝ) 1) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type v) [LinearOrder I] (V : I → Type w)
            [∀ i, Fintype (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (A : ReducedGraph k I) (G : KGraph k (Sigma V))
              (R : (∀ X, Fin (A.size X)) →
                ∀ Y : Finset I, Finset (LocalVertices V Y))
              (dtop : (∀ X, Fin (A.size X)) → Face k I → ℝ),
              (∀ χ Y, 0 < Y.card → Y.card < k →
                RegularOn (R χ Y) (lowerDomain (R χ) Y)
                  (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I))
                  (dlow Y.card) η) →
              (∀ χ e, A.sectionTuple χ e ∈ A.tuples e →
                dtop χ e ∈ Set.Icc dmin 1 ∧
                RegularOn (R χ e.val) (lowerDomain (R χ) e.val)
                  (FacePartition.FaceTest Q e) (dtop χ e) δ ∧
                ∀ x ∈ R χ e.val, toEdge x ∈ G.edges) →
              ∀ e : ReducedGraph.Embedding F A,
                ∃ f : KGraph.Embedding F G, ∀ j, (f j).fst = e.vertexMap j := by
  let L := completeFaces (I := J) (k - 1)
  have hLpos : ∀ Y ∈ L, 0 < Y.card := completeFaces_positive _
  have hLclosed : DownClosed L := completeFaces_downClosed _
  have hLrank : ∀ Y ∈ L, Y.card < k := by
    intro Y hY
    have h := ((mem_completeFaces (k - 1) Y).mp hY).2
    omega
  have hfaces : ∀ X ∈ F.edges, ∀ Y, Y ⊆ X → 0 < Y.card →
      Y.card < X.card → Y ∈ L := by
    intro X hX Y _ hY hYX
    apply (mem_completeFaces (k - 1) Y).mpr
    have hXcard := F.uniform X hX
    exact ⟨hY, by omega⟩
  obtain ⟨δ, hδ, hstrong⟩ := exists_top_tolerance_for_strong_typed_embedding
    F L hk hLpos hLclosed hLrank hfaces hdmin
  refine ⟨δ, hδ, ?_⟩
  intro dlow hdlow
  obtain ⟨η, hη, Q, hQ, N, hN, hconstruct⟩ :=
    hstrong (fun Y => dlow Y.card) (fun Y hY => hdlow Y.card (hLpos Y hY) (hLrank Y hY))
  refine ⟨η, hη, Q, hQ, N, hN, ?_⟩
  intro n hn I instI V instV instSigma hsize A G R dtop hlow htop e
  let φ := e.vertexMap
  let S := R e.faceColours
  let D (X : Finset J) : ℝ :=
    if h : X.card = k then dtop e.faceColours (Face.map φ ⟨X, h⟩) else 0
  have hselected (X : Finset J) (hX : X ∈ F.edges) :=
    htop e.faceColours (Face.map φ ⟨X, F.uniform X hX⟩) (e.map_edge X hX)
  apply hconstruct n hn I V hsize φ (pullbackRelations φ S) G D
  · intro X hX
    simpa only [D, dite_eq_left (F.uniform X hX)] using (hselected X hX).1
  · intro Y hY
    have hcard : (Y.image φ).card = Y.card := Finset.card_image_of_injective _ φ.injective
    apply regularOn_pullbackRelations φ S Y φ.injective.injOn (hLpos Y hY)
    simpa only [S, hcard] using
      hlow e.faceColours (Y.image φ) (by rw [hcard]; exact hLpos Y hY)
        (by rw [hcard]; exact hLrank Y hY)
  · intro X hX
    have hcard : (X.image φ).card = k := by
      rw [Finset.card_image_of_injective _ φ.injective, F.uniform X hX]
    have hmap : Face.map φ ⟨X, F.uniform X hX⟩ = (⟨X.image φ, hcard⟩ : Face k I) := by
      apply Subtype.ext
      exact Finset.map_eq_image _ _
    have hreg := (hselected X hX).2.1
    rw [hmap] at hreg
    apply regularOn_pullbackRelations φ S X φ.injective.injOn
      (by rw [F.uniform X hX]; exact hk)
    have hreg' : ∀ (s : ℕ) (hs : (X.image φ).card = s),
        RegularOn (S (X.image φ)) (lowerDomain S (X.image φ))
          (FacePartition.FaceTest Q (⟨X.image φ, hs⟩ : Face s I)) (D X) δ := by
      intro s hs
      have hsk : s = k := hs.symm.trans hcard
      cases hsk
      simpa only [S, D, dite_eq_left (F.uniform X hX), hmap] using hreg
    exact hreg' _ rfl
  · intro X hX x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [typedLocalEdge_pull]
    have hcard : (X.image φ).card = k := by
      rw [Finset.card_image_of_injective _ φ.injective, F.uniform X hX]
    have hmap : Face.map φ ⟨X, F.uniform X hX⟩ = (⟨X.image φ, hcard⟩ : Face k I) := by
      apply Subtype.ext
      exact Finset.map_eq_image _ _
    have hhost := (hselected X hX).2.2
    rw [hmap] at hhost
    exact hhost y hy

end SingletonTransfer.Regularity.PartiteComplex
