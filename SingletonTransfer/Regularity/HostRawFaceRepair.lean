module

public import SingletonTransfer.Regularity.ParentRawFaceHostErrors
public import SingletonTransfer.Regularity.RawFaceHostSource
public import SingletonTransfer.Regularity.HostSourceTransport
public import SingletonTransfer.Regularity.HostParentCollisionMass
public import SingletonTransfer.Regularity.HostWeightedSourceEdits

/-!
# Actual raw-profile repair at every positive lower rank

The new lower hierarchy decodes the actual bounded raw face source. Its
weighted original-host edits cost only the upper rank factor; actual
parent collisions cost choose(k,2)/m. Neither charge depends on the raw
alphabet or the final number of children.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open ComplexPartition LocalVertices VertexRefinement WeightedKernel

universe u v w z t s

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type w}
  [∀ i, Fintype (V i)] {J : Type v} [Fintype J] {W : J → Type z}
  [∀ j, Fintype (W j)] {Host : Type t} [Fintype Host] [DecidableEq Host]
  {Outside : Type s} {b : ℕ → ℕ} {T n r : ℕ}

/-- An actual lower-rank source repair gives one explicit new-profile
decoder on the original host, whose true error mass is at most
`(r+2)*ν + choose(r+2,2)/card I`. The same raw partition is kept outside new crossing faces. -/
theorem parent_raw_face_profile_decoder_mass_le
    (A : FacePartition (r + 2) I V) (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hn : 0 < n) (hI : 0 < Fintype.card I) (hsize : ∀ i, Fintype.card (V i) = n)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (outside : Finset Host → Outside)
    (Q : Labeling W (r + 1) b) (decodeTop : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) b → Fin T)
    (L' : Finset (Sigma V) → Fin T)
    (hNew : ∀ (D : Face (r + 1) J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decodeTop D (ofAssignment (Q.restrict D.val) y))
    {ν : ℝ}
    (hlower : mass (hostEdgeWeight (r + 1))
      (changedLabels (A.rawFaceHostSource hA hT) L') ≤ ν) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    let decode := fun y : Σ e : Face (r + 2) J, ComplexPartition.Profile e.val (r + 1) b =>
      A.parentRawFaceProfileDecoder τ decodeTop (raw ∅) y.1 y.2
    mass (hostEdgeWeight (r + 2)) (changedLabels raw
      (Sum.elim id decode ∘ patchHostHierarchyPartition (k := r + 2) newι raw Q)) ≤
        ((r + 2 : ℕ) : ℝ) * ν + ((r + 2).choose 2 : ℝ) / (Fintype.card I : ℝ) := by
  intro newι raw decode
  let c₀ : Fin T := ⟨0, hT⟩
  let L := transportHostSource oldι (fun _ => c₀) (A.rawFaceHostSource hA hT)
  let Lnew := transportHostSource oldι (fun _ => c₀) L'
  have hOldRead (D : Face (r + 1) I) (y : LocalVertices V D.val) :
      (L ((toEdge y).image oldι)).val = (A.label D y).val := by
    dsimp only [L]
    rw [transportHostSource_apply, A.rawFaceHostSource_toEdge hA hT D y]
    rfl
  have hNewRead (D : Face (r + 1) J) (y : LocalVertices W D.val) :
      Lnew ((toEdge y).image newι) = decodeTop D (ofAssignment (Q.restrict D.val) y) := by
    have h := transportHostSource_apply oldι (fun _ => c₀) L'
      ((toEdge y).image (vertexMap τ ι))
    rw [Finset.image_image] at h
    exact h.trans (hNew D y)
  have herr := A.changedLabels_parentRawFaceProfileDecoder_subset τ ι hι oldι outside
    Q decodeTop L Lnew hOldRead hNewRead
  have htotal : Fintype.card (Sigma V) = Fintype.card I * n := by
    simp only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id]
  have hOldPos : 0 < Fintype.card (Sigma V) := by
    rw [htotal]
    exact Nat.mul_pos hI hn
  have hHostPos : 0 < Fintype.card Host :=
    hOldPos.trans_le (Fintype.card_le_of_injective oldι oldι.injective)
  have hLowerHost : mass (hostEdgeWeight (r + 1)) (changedLabels L Lnew) ≤ ν := by
    exact (mass_host_transportHostSource_edits_le oldι (fun _ => c₀)
      (A.rawFaceHostSource hA hT) L' hOldPos (r + 1)).trans hlower
  have hCollision : mass (hostEdgeWeight (r + 2))
      ((parentCollisionGraph (W := W) τ (r + 2)).edges.image (Finset.image newι)) ≤
        ((r + 2).choose 2 : ℝ) / (Fintype.card I : ℝ) :=
    mass_host_parentCollisionGraph_image_le_of_equal_old_classes τ ι hι
      oldι newι (r + 2) n (by omega) hn hI hsize
  have hcoface := mass_host_coface_source_edit_mass_le L Lnew
    (by omega : 0 < r + 2) hHostPos
  have hmass := (mass_mono (hostEdgeWeight_nonneg (r + 2)) herr).trans
    ((mass_union_le (hostEdgeWeight_nonneg (r + 2)) _ _).trans
      (add_le_add hcoface hCollision))
  exact hmass.trans (add_le_add
    (mul_le_mul_of_nonneg_left hLowerHost (Nat.cast_nonneg (r + 2))) le_rfl)

end SingletonTransfer.Regularity.FacePartition
