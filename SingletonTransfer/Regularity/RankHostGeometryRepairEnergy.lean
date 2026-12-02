module

public import SingletonTransfer.Regularity.RankHostGeometryRepair
public import SingletonTransfer.Regularity.RankHostSourceProgress
public import SingletonTransfer.Regularity.HostRawFaceRepairEnergy

/-!
# Actual full-profile repair of a bundled arbitrary-rank geometry

The lower-rank constructor may decode its source from the whole local
hierarchy profile. Its actual weighted edit bound controls the raw
upper-rank patch on the original host, including genuine parent
collisions. These wrappers use precisely the repaired geometric state.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement WeightedKernel FacePartition LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]
  (S : RankHostGeometry.{u, v} r Host)
  (A : FacePartition (r + 2) S.Index S.Vertex)
  {J : Type} [Fintype J] [LinearOrder J] {W : J → Type u}
  [∀ j, Fintype (W j)]
  (a : ℕ → ℕ) (h : ℕ)
  (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
  (han : ∀ j, j ∉ Finset.Icc 2 (r + 1) → a j = 1)
  (hh : 0 < h) (hJ : 0 < Fintype.card J)
  (hsize : ∀ j, Fintype.card (W j) = h)
  (τ : J → S.Index) (ι : ∀ j, W j ↪ S.Vertex (τ j))
  (hinj : Function.Injective (vertexMap τ ι))
  (Q : Labeling W (r + 1) a)

/-- The real full-profile decoder and lower-source edits give the fixed
original-source numerical Step of the exact repaired geometry. -/
theorem fixedHostState_step_repair {T c : ℕ}
    (hCapture : A.CapturesHierarchy S.hierarchy)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (decode : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) a → Fin T)
    (L' : Finset (Sigma S.Vertex) → Fin T)
    (hNew : ∀ (D : Face (r + 1) J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode D (ofAssignment (Q.restrict D.val) y))
    {ξ : ℝ} (hlower : mass (hostEdgeWeight (r + 1))
      (changedLabels (A.rawFaceHostSource hA hT) L') ≤ ξ)
    (H : Finset Host → Fin c) :
    FixedHostState.Step (hostEdgeWeight (r + 2)) (S.toState H)
      (FixedHostState.ofPartition (S.rawPartition A) H)
      ((S.repair A a h ha han hh hJ hsize τ ι hinj Q).toState H)
      (2 * c * (((r + 2 : ℕ) : ℝ) * ξ +
        ((r + 2).choose 2 : ℝ) / (Fintype.card S.Index : ℝ))) :=
  fixedHostState_step_raw_face_repair S.hierarchy A hCapture hA hT
    S.order_pos S.index_pos S.class_card τ ι hinj S.embedding S.outside Q
    decode L' hNew hlower H

/-- A genuine average gap survives repair with the exact positive gain
used by the finite source-stopping construction. -/
theorem strict_gain_repair {T c : ℕ}
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hcollision : 2 * (r + 2).choose 2 ≤ Fintype.card S.Index)
    (decode : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) a → Fin T)
    (L' : Finset (Sigma S.Vertex) → Fin T)
    (hNew : ∀ (D : Face (r + 1) J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode D (ofAssignment (Q.restrict D.val) y))
    {ξ ν : ℝ} (hlower : mass (hostEdgeWeight (r + 1))
      (changedLabels (A.rawFaceHostSource hA hT) L') ≤ ξ)
    (H : Finset Host → Fin c) (hdiscard : S.DiscardBudget (1 / 2))
    (hgap : (ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face (r + 2) S.Index) <
      A.familyEnergy (fun j e => labelCell (S.rankSource H e) j) -
        hierarchyColourEnergy S.hierarchy (S.rankSource H))
    (hbudget : 2 * c * (((r + 2 : ℕ) : ℝ) * ξ +
      ((r + 2).choose 2 : ℝ) / (Fintype.card S.Index : ℝ)) ≤ rankRepairedGain (r + 2) c ν) :
    (S.toState H).energy (hostEdgeWeight (r + 2)) + rankRepairedGain (r + 2) c ν <
      ((S.repair A a h ha han hh hJ hsize τ ι hinj Q).toState H).energy
        (hostEdgeWeight (r + 2)) := by
  have hretained : (1 / 2 : ℝ) * Fintype.card Host ≤ Fintype.card (Sigma S.Vertex) := by
    simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using
      S.retained_card_ge hdiscard
  rw [S.energy_toState, (S.repair A a h ha han hh hJ hsize τ ι hinj Q).energy_toState]
  exact strict_host_gain_after_raw_face_repair (δ := ν / ((c : ℝ) + 1))
    S.hierarchy A hA hT S.order_pos S.index_pos hcollision S.class_card
    τ ι hinj S.embedding S.outside Q decode L' hNew hlower H S.host_card_pos
    hretained hgap hbudget

end SingletonTransfer.Regularity.RankHostGeometry
