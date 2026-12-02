module

public import SingletonTransfer.Regularity.PairHostGeometry
public import SingletonTransfer.Regularity.HostRawTripleRepairStep

/-!
# Actual raw repair preserves the fixed-host geometric state

The new outside alphabet is exactly the old raw face-profile alphabet.
Its size is bounded by the actual old face count times T cubed. The true
pair source and common decoder supply the numerical Step for the bundled
geometry, while the unchanged original H supplies the same strict gain.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {Host : Type v} [Fintype Host] [DecidableEq Host]
  (S : PairHostGeometry.{u, v} Host)
  (A : FacePartition 3 S.Index S.Vertex)
  {J : Type} [Fintype J] [LinearOrder J] {W : J → Type u}
  [∀ j, Fintype (W j)]
  (M h : ℕ) (hM : 0 < M) (hh : 0 < h) (hJ : 0 < Fintype.card J)
  (hsize : ∀ j, Fintype.card (W j) = h)
  (τ : J → S.Index) (ι : ∀ j, W j ↪ S.Vertex (τ j))
  (hinj : Function.Injective (vertexMap τ ι))
  (Q : Labeling W 2 (rankTwoAlphabet M))

omit [Fintype Host] in
/-- The exact raw outside alphabet has a uniform numerical bound. -/
theorem outside_card_repair_le {T : ℕ} (hA : ∀ X, A.size X ≤ T) :
    Fintype.card (S.repair A M h hM hh hJ hsize τ ι hinj Q).Outside ≤
      Fintype.card S.Outside + (Fintype.card S.Index).choose 3 * T ^ 3 := by
  change Fintype.card (S.Outside ⊕ (Σ e : Face 3 S.Index, A.Profile e)) ≤ _
  rw [Fintype.card_sum, Fintype.card_sigma]
  apply Nat.add_le_add_left
  calc
    ∑ e : Face 3 S.Index, Fintype.card (A.Profile e) ≤
        ∑ _e : Face 3 S.Index, T ^ 3 := by
      apply Finset.sum_le_sum
      intro e _
      rw [A.profile_card e]
      calc
        _ ≤ ∏ _j : Fin 3, T := Finset.prod_le_prod (fun j _ => hA _)
        _ = T ^ 3 := by simp
    _ = (Fintype.card S.Index).choose 3 * T ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_id, Face.card]

omit [Fintype Host] in
/-- A genuine child-count bound controls all new numerical state components. -/
theorem complexity_repair_le {T U : ℕ} (hA : ∀ X, A.size X ≤ T)
    (hcount : Fintype.card J ≤ U) :
    (S.repair A M h hM hh hJ hsize τ ι hinj Q).complexity ≤
      max U (max M (Fintype.card S.Outside +
        (Fintype.card S.Index).choose 3 * T ^ 3)) := by
  exact max_le_max hcount (max_le_max le_rfl
    (S.outside_card_repair_le A M h hM hh hJ hsize τ ι hinj Q hA))

/-- Actual raw capture and actual pair decoder edits give the state Step.
Every represented source is exactly H. -/
theorem fixedHostState_step_repair {T c : ℕ}
    (hCapture : A.CapturesHierarchy S.hierarchy)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (decode₂ : ∀ _D : Face 2 J, Fin M → Fin T)
    (L' : Finset (Sigma S.Vertex) → Fin T)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode₂ D (Q.topLabel D y))
    {ξ : ℝ}
    (hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma S.Vertex) : ℝ) ^ 2 ≤
        ξ + 1 / (Fintype.card S.Index : ℝ))
    (H : Finset Host → Fin c) :
    FixedHostState.Step (hostEdgeWeight 3) (S.toState H)
      (FixedHostState.ofPartition (S.rawPartition A) H)
      ((S.repair A M h hM hh hJ hsize τ ι hinj Q).toState H)
      (6 * c * ξ + 12 * c / (Fintype.card S.Index : ℝ)) := by
  exact fixedHostState_step_raw_triple_repair S.hierarchy A hCapture hA hT
    S.order_pos S.index_pos S.class_card τ ι hinj S.embedding S.outside Q
    decode₂ L' hNew hpair H

/-- Actual high raw gain survives repair on the bundled geometric state. -/
theorem strict_gain_repair {T c : ℕ}
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hI : 3 ≤ Fintype.card S.Index)
    (decode₂ : ∀ _D : Face 2 J, Fin M → Fin T)
    (L' : Finset (Sigma S.Vertex) → Fin T)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode₂ D (Q.topLabel D y))
    {ξ ρ δ : ℝ}
    (hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma S.Vertex) : ℝ) ^ 2 ≤
        ξ + 1 / (Fintype.card S.Index : ℝ))
    (H : Finset Host → Fin c) (hN : 0 < Fintype.card Host) (hρ : ρ ≤ 1)
    (hdiscard : S.DiscardBudget ρ)
    (hgap : δ ^ 2 * Fintype.card (Face 3 S.Index) <
      A.familyEnergy (fun j e => labelCell
        (hostFaceSource (fun E => H (E.image S.embedding)) e) j) -
        hierarchyColourEnergy (k := 3) S.hierarchy
          (hostFaceSource (fun E => H (E.image S.embedding))))
    (hbudget : 6 * c * ξ + 12 * c / (Fintype.card S.Index : ℝ) ≤
      (δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3) / 2) :
    (S.toState H).energy (hostEdgeWeight 3) +
        (δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3) / 2 <
      ((S.repair A M h hM hh hJ hsize τ ι hinj Q).toState H).energy
        (hostEdgeWeight 3) := by
  rw [S.energy_toState H,
    (S.repair A M h hM hh hJ hsize τ ι hinj Q).energy_toState H]
  exact strict_host_gain_after_raw_triple_repair S.hierarchy A hA hT S.order_pos hI
    S.class_card τ ι hinj S.embedding S.outside Q decode₂ L' hNew hpair H hN hρ
    (S.retained_card_ge hdiscard) hgap hbudget

end SingletonTransfer.Regularity.PairHostGeometry
