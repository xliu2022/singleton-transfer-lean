module

public import SingletonTransfer.Regularity.ParentRawTripleHostErrors
public import SingletonTransfer.Regularity.RawPairHostSource
public import SingletonTransfer.Regularity.HostSourceTransport
public import SingletonTransfer.Regularity.HostParentCollisionMass
public import SingletonTransfer.Regularity.HostPairRepairBudget

/-!
# Actual raw triple-profile repair on one original host

The bounded raw pair labels and their actual full-domain approximation
are extended through the same old vertex embedding, with one common
outside colour. The resulting actual pair disagreements and actual
parent-collision triples pay the entire raw-profile decoder error.
No regularity of the supplied new pair hierarchy is assumed or needed
for this transport and accounting step.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open ComplexPartition LocalVertices VertexRefinement WeightedKernel

universe u v w z t s r

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type w}
  [∀ i, Fintype (V i)] {J : Type v} [Fintype J] {W : J → Type z}
  [∀ j, Fintype (W j)] {Host : Type t} [Fintype Host] [DecidableEq Host]
  {Outside : Type s} {b : ℕ → ℕ} {T n : ℕ}

/-- An actual old-domain pair repair gives one explicit new-profile
decoder on the original host, whose true error mass is at most
`3 * ν + 6 / card I`. The same raw partition is kept outside new triples. -/
theorem parent_raw_profile_decoder_mass_le
    (A : FacePartition 3 I V) (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hn : 0 < n) (hI : 0 < Fintype.card I) (hsize : ∀ i, Fintype.card (V i) = n)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (outside : Finset Host → Outside)
    (Q : Labeling W 2 b) (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T)
    (L' : Finset (Sigma V) → Fin T)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode₂ D (Q.topLabel D y))
    {ν : ℝ}
    (hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (Fintype.card I : ℝ)) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    let decode := fun y : Σ e : Face 3 J, ComplexPartition.Profile e.val 2 b =>
      A.parentRawProfileDecoder τ decode₂ (raw ∅) y.1 y.2
    mass (hostEdgeWeight 3) (changedLabels raw
      (Sum.elim id decode ∘ patchHostHierarchyPartition (k := 3) newι raw Q)) ≤
        3 * ν + 6 / (Fintype.card I : ℝ) := by
  intro newι raw decode
  let c₀ : Fin T := ⟨0, hT⟩
  let L := transportHostSource oldι (fun _ => c₀) (A.rawPairHostSource hA hT)
  let Lnew := transportHostSource oldι (fun _ => c₀) L'
  have hOldRead (D : Face 2 I) (y : LocalVertices V D.val) :
      (L ((toEdge y).image oldι)).val = (A.label D y).val := by
    dsimp only [L]
    rw [transportHostSource_apply, A.rawPairHostSource_toEdge hA hT D y]
    rfl
  have hNewRead (D : Face 2 J) (y : LocalVertices W D.val) :
      Lnew ((toEdge y).image newι) = decode₂ D (Q.topLabel D y) := by
    have h := transportHostSource_apply oldι (fun _ => c₀) L'
      ((toEdge y).image (vertexMap τ ι))
    rw [Finset.image_image] at h
    exact h.trans (hNew D y)
  have herr := A.changedLabels_parentRawProfileDecoder_subset τ ι hι oldι outside
    Q decode₂ L Lnew hOldRead hNewRead
  have htotal : Fintype.card (Sigma V) = Fintype.card I * n := by
    simp only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id]
  have hOldPos : 0 < Fintype.card (Sigma V) := by
    rw [htotal]
    exact Nat.mul_pos hI hn
  have hHostPos : 0 < Fintype.card Host :=
    hOldPos.trans_le (Fintype.card_le_of_injective oldι oldι.injective)
  have hPairHost : 2 * ((changedLabels L Lnew).card : ℝ) /
      (Fintype.card Host : ℝ) ^ 2 ≤ ν + 1 / (Fintype.card I : ℝ) := by
    have h := normalized_transportHostSource_edits_le oldι (fun _ => c₀)
      (A.rawPairHostSource hA hT) L' hOldPos 2
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_mul] at h
    exact h.trans hpair
  have hCollision : mass (hostEdgeWeight 3)
      ((parentCollisionGraph (W := W) τ 3).edges.image (Finset.image newι)) ≤
        3 / (Fintype.card I : ℝ) := by
    have h := mass_host_parentCollisionGraph_image_le_of_equal_old_classes τ ι hι
      oldι newι 3 n (by decide) hn hI hsize
    simpa only [show Nat.choose 3 2 = 3 by decide, Nat.cast_ofNat] using h
  exact mass_host_triple_decoder_errors_le raw (patchHostHierarchyPartition (k := 3) newι raw Q)
    (Sum.elim id decode) L Lnew
    ((parentCollisionGraph (W := W) τ 3).edges.image (Finset.image newι))
    hHostPos herr hPairHost hCollision

variable [Fintype Outside] {C : Type r} [Fintype C]

/-- Every unchanged original triple source has the same explicit repair
energy loss, independent of the old raw pair alphabet and child count. -/
theorem partitionColourEnergy_host_raw_pair_repair_le
    (A : FacePartition 3 I V) (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hn : 0 < n) (hI : 0 < Fintype.card I) (hsize : ∀ i, Fintype.card (V i) = n)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (outside : Finset Host → Outside)
    (Q : Labeling W 2 b) (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T)
    (L' : Finset (Sigma V) → Fin T)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode₂ D (Q.topLabel D y))
    {ν : ℝ}
    (hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (Fintype.card I : ℝ))
    (H : Finset Host → C) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    partitionColourEnergy (hostEdgeWeight 3) raw H ≤
      partitionColourEnergy (hostEdgeWeight 3) (patchHostHierarchyPartition (k := 3) newι raw Q) H +
        6 * Fintype.card C * ν + 12 * Fintype.card C / (Fintype.card I : ℝ) := by
  intro newι raw
  let decode := fun y : Σ e : Face 3 J, ComplexPartition.Profile e.val 2 b =>
    A.parentRawProfileDecoder τ decode₂ (raw ∅) y.1 y.2
  exact partitionColourEnergy_host_pair_repair_le raw
    (patchHostHierarchyPartition (k := 3) newι raw Q) (Sum.elim id decode) H
    (A.parent_raw_profile_decoder_mass_le hA hT hn hI hsize τ ι hι oldι outside Q decode₂ L' hNew hpair)

end SingletonTransfer.Regularity.FacePartition
