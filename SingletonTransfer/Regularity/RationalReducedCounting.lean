module

public import SingletonTransfer.Regularity.RationalTypedCounting
public import SingletonTransfer.Regularity.RationalReducedCountingParameters
public import SingletonTransfer.Regularity.ReducedComplexEmbedding

/-! Rational strong counting lifts actual coherent reduced embeddings. -/

@[expose] public section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v w
variable {J : Type u} [Fintype J] [LinearOrder J] {k : ℕ}

def rationalReducedCountingCutoff (F : KGraph k J) (τ : ℚ) (d : ℕ → ℚ) : ℕ :=
  rationalTypedCountingCutoff (Fintype.card J)
    ((1/2 : ℚ)*τ^F.edges.card*rationalLowerProduct (J := J) k d)

attribute [local instance] Classical.propDecidable

theorem rational_reduced_embedding_counting (F : KGraph k J) (hk : 0 < k)
    {τ : ℚ} (hτ : 0 < τ) (dlow : ℕ → ℚ)
    (hdlow : ∀ j, 0 < j → j < k → dlow j ∈ Set.Ioc (0 : ℚ) 1)
    (n : ℕ) (hn : rationalReducedCountingCutoff F τ dlow ≤ n)
    (I : Type v) [LinearOrder I] (V : I → Type w)
    [∀ i, Fintype (V i)] [DecidableEq (Sigma V)]
    (hsize : ∀ i, Fintype.card (V i) = n)
    (A : ReducedGraph k I) (G : KGraph k (Sigma V))
    (R : (∀ X, Fin (A.size X)) → ∀ Y : Finset I, Finset (LocalVertices V Y))
    (dtop : (∀ X, Fin (A.size X)) → Face k I → ℝ)
    (hlow : ∀ χ Y, 0 < Y.card → Y.card < k →
      RegularOn (R χ Y) (lowerDomain (R χ) Y)
        (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (dlow Y.card : ℝ)
        (rationalReducedLowerTolerance (J := J) k dlow : ℝ))
    (htop : ∀ χ e, A.sectionTuple χ e ∈ A.tuples e →
      dtop χ e ∈ Set.Icc (τ : ℝ) 1 ∧
      RegularOn (R χ e.val) (lowerDomain (R χ) e.val)
        (FacePartition.FaceTest (rationalReducedTestCount F τ dlow) e) (dtop χ e)
        (rationalTopTolerance F.edges.card τ : ℝ) ∧
      ∀ x ∈ R χ e.val, toEdge x ∈ G.edges)
    (e : ReducedGraph.Embedding F A) :
    ∃ E : Finset (KGraph.Embedding F G),
      (1/4 : ℝ)*(τ : ℝ)^F.edges.card*
        (∏ Y ∈ rationalCountingFaces (J := J) (k-1), (dlow Y.card : ℝ))*
        (n : ℝ)^Fintype.card J ≤ E.card ∧
      ∀ f ∈ E, ∀ j, (f j).fst = e.vertexMap j := by
  let L := rationalCountingFaces (J := J) (k-1)
  have hLeq : L = completeFaces (I := J) (k-1) := rationalCountingFaces_eq _
  have hLpos : ∀ Y ∈ L, 0 < Y.card := by
    rw [hLeq]
    exact completeFaces_positive _
  have hLclosed : DownClosed L := by
    rw [hLeq]
    exact completeFaces_downClosed _
  have hLrank : ∀ Y ∈ L, Y.card < k := by
    intro Y hY
    rw [hLeq] at hY
    have h := ((mem_completeFaces (k-1) Y).mp hY).2
    omega
  have hfaces : ∀ X ∈ F.edges, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L := by
    intro X hX Y _ hY hYX
    rw [hLeq]
    apply (mem_completeFaces (k-1) Y).mpr
    have hXcard := F.uniform X hX
    exact ⟨hY, by omega⟩
  let φ := e.vertexMap
  let S := R e.faceColours
  let D (X : Finset J) : ℝ :=
    if h : X.card = k then dtop e.faceColours (Face.map φ ⟨X, h⟩) else 0
  have hselected (X : Finset J) (hX : X ∈ F.edges) :=
    htop e.faceColours (Face.map φ ⟨X, F.uniform X hX⟩) (e.map_edge X hX)
  refine rational_strong_typed_counting F L hk hLpos hLclosed hLrank hfaces hτ
    (fun Y => dlow Y.card) (fun Y hY => hdlow Y.card (hLpos Y hY) (hLrank Y hY))
    n hn I V hsize φ (pullbackRelations φ S) G D ?_ ?_ ?_ ?_
  · intro X hX
    simpa only [D, dite_eq_left (F.uniform X hX)] using (hselected X hX).1
  · intro Y hY
    have hcard : (Y.image φ).card = Y.card := Finset.card_image_of_injective _ φ.injective
    apply regularOn_pullbackRelations φ S Y φ.injective.injOn (hLpos Y hY)
    simpa only [S, hcard, rationalReducedLowerTolerance, rationalLowerProduct, L] using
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
          (FacePartition.FaceTest (rationalReducedTestCount F τ dlow)
            (⟨X.image φ, hs⟩ : Face s I)) (D X) (rationalTopTolerance F.edges.card τ : ℝ) := by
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
