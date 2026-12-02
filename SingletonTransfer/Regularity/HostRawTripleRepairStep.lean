module

public import SingletonTransfer.Regularity.HostRawTripleRepair
public import SingletonTransfer.Regularity.HostPatchRefinement
public import SingletonTransfer.Regularity.HostTripleEnergyIncrement

/-!
# Actual geometric pair repair as a fixed-host step

The raw partition captures the old pair hierarchy. Its genuine repaired
pair source and new hierarchy supply one actual common decoder, whose
mass has already been proved. Encoding those finite maps gives exactly
the Step required by fixed-host stabilization. A quantified raw triple
gain survives whenever the explicit repair budget fits below it.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open ComplexPartition LocalVertices VertexRefinement WeightedKernel

universe u v w z t s

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type w}
  [∀ i, Fintype (V i)] {J : Type v} [Fintype J] {W : J → Type z}
  [∀ j, Fintype (W j)] {Host : Type t} [Fintype Host] [DecidableEq Host]
  {Outside : Type s} [Fintype Outside] {a b : ℕ → ℕ} {T n c : ℕ}

/-- The actual raw face refinement and actual repaired hierarchy form a
valid numerical state step, at the unchanged original-host source. -/
theorem fixedHostState_step_raw_triple_repair
    (P : Labeling V 2 a) (A : FacePartition 3 I V) (hCapture : A.CapturesHierarchy P)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hn : 0 < n) (hI : 0 < Fintype.card I) (hsize : ∀ i, Fintype.card (V i) = n)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (outside : Finset Host → Outside) (Q : Labeling W 2 b)
    (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T) (L' : Finset (Sigma V) → Fin T)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode₂ D (Q.topLabel D y))
    {ν : ℝ}
    (hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (Fintype.card I : ℝ))
    (H : Finset Host → Fin c) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    FixedHostState.Step (hostEdgeWeight 3)
      (FixedHostState.ofPartition (patchHostHierarchyPartition (k := 3) oldι outside P) H)
      (FixedHostState.ofPartition raw H)
      (FixedHostState.ofPartition (patchHostHierarchyPartition (k := 3) newι raw Q) H)
      (6 * c * ν + 12 * c / (Fintype.card I : ℝ)) := by
  intro newι raw
  let decode := fun y : Σ e : Face 3 J, ComplexPartition.Profile e.val 2 b =>
    A.parentRawProfileDecoder τ decode₂ (raw ∅) y.1 y.2
  apply fixedHostState_step_of_pair_repair
    (patchHostHierarchyPartition (k := 3) oldι outside P) raw
    (patchHostHierarchyPartition (k := 3) newι raw Q) (Sum.elim id decode) H
  · exact patchHostHierarchyPartition_factors_of_captures oldι outside P A hCapture (by decide)
  · exact A.parent_raw_profile_decoder_mass_le hA hT hn hI hsize τ ι hι oldι
      outside Q decode₂ L' hNew hpair

/-- The actual high-gap branch retains a positive fixed-host increment
after a genuine repair whose stated error budget costs at most half the
uniform gain. Both potentials use exactly the same original source H. -/
theorem strict_host_gain_after_raw_triple_repair
    (P : Labeling V 2 a) (A : FacePartition 3 I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hn : 0 < n) (hI : 3 ≤ Fintype.card I) (hsize : ∀ i, Fintype.card (V i) = n)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (outside : Finset Host → Outside) (Q : Labeling W 2 b)
    (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T) (L' : Finset (Sigma V) → Fin T)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decode₂ D (Q.topLabel D y))
    {ν ρ δ : ℝ}
    (hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (Fintype.card I : ℝ))
    (H : Finset Host → Fin c) (hN : 0 < Fintype.card Host) (hρ : ρ ≤ 1)
    (hretained : (1 - ρ) * (Fintype.card Host : ℝ) ≤ Fintype.card (Sigma V))
    (hgap : δ ^ 2 * Fintype.card (Face 3 I) <
      A.familyEnergy (fun j e => labelCell (hostFaceSource (fun E => H (E.image oldι)) e) j) -
        hierarchyColourEnergy (k := 3) P (hostFaceSource (fun E => H (E.image oldι))))
    (hbudget : 6 * c * ν + 12 * c / (Fintype.card I : ℝ) ≤
      (δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3) / 2) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    partitionColourEnergy (hostEdgeWeight 3)
        (patchHostHierarchyPartition (k := 3) oldι outside P) H +
      (δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3) / 2 <
        partitionColourEnergy (hostEdgeWeight 3)
          (patchHostHierarchyPartition (k := 3) newι raw Q) H := by
  intro newι raw
  have hIpos : 0 < Fintype.card I := lt_of_lt_of_le (by decide : 0 < 3) hI
  have hgain := partitionColourEnergy_host_triple_gain_of_hierarchy_gap
    oldι outside H P A hsize hI hn hN hρ hretained hgap
  have hrepair := A.partitionColourEnergy_host_raw_pair_repair_le hA hT hn hIpos hsize
    τ ι hι oldι outside Q decode₂ L' hNew hpair H
  simp only [Fintype.card_fin] at hrepair
  linarith only [hgain, hrepair, hbudget]

end SingletonTransfer.Regularity.FacePartition
