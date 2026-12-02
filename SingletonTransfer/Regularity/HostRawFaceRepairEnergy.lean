module

public import SingletonTransfer.Regularity.HostRawFaceRepair
public import SingletonTransfer.Regularity.HostPatchRefinement
public import SingletonTransfer.Regularity.GeneralHostEnergyIncrement
public import SingletonTransfer.Regularity.FiniteHostState

/-!
# Actual raw face repair and fixed-source energy at every rank

The same actual decoder controls both the numerical state Step and its
energy loss. A genuine high average gap survives a real geometric repair
whose original-host weighted lower-face edits satisfy the stated budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

variable {Host : Type u} [Fintype Host] {A : Type v} [Fintype A]
  {B : Type w} [Fintype B] {C : Type z} [Fintype C]

/-- Actual decoder mass pays the energy loss at an unchanged source. -/
theorem partitionColourEnergy_host_le_of_same_source_decoder_error
    (k : ℕ) (p : Finset Host → A) (q : Finset Host → B)
    (decode : B → A) (H : Finset Host → C) {β : ℝ}
    (herr : mass (hostEdgeWeight k) (changedLabels p (decode ∘ q)) ≤ β) :
    partitionColourEnergy (hostEdgeWeight k) p H ≤
      partitionColourEnergy (hostEdgeWeight k) q H + 2 * Fintype.card C * β := by
  have he := partitionColourEnergy_le_of_decoder_source_edit
    (hostEdgeWeight_nonneg k) p q decode H H
  have hs : changedLabels H H = ∅ := by
    ext E
    simp only [mem_changedLabels, ne_self_iff_false, Finset.notMem_empty]
  have hz : mass (hostEdgeWeight (A := Host) k) ∅ = 0 := Finset.sum_empty
  rw [hs, hz, mul_zero, add_zero] at he
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left herr (by positivity)))

omit [Fintype C] in
/-- The actual refinement and decoder form a numerical Step at any rank. -/
theorem fixedHostState_step_of_source_repair
    {D : Type z} [Fintype D] {c : ℕ}
    (k : ℕ) (old : Finset Host → D) (raw : Finset Host → A)
    (repaired : Finset Host → B) (decode : B → A) (H : Finset Host → Fin c)
    (href : old.FactorsThrough raw) {β : ℝ}
    (herr : mass (hostEdgeWeight k) (changedLabels raw (decode ∘ repaired)) ≤ β) :
    FixedHostState.Step (hostEdgeWeight k)
      (FixedHostState.ofPartition old H) (FixedHostState.ofPartition raw H)
      (FixedHostState.ofPartition repaired H) (2 * c * β) := by
  apply FixedHostState.step_ofPartition _ old raw repaired H href decode
  exact mul_le_mul_of_nonneg_left herr (by positivity)

end SingletonTransfer.Regularity.VertexRefinement

namespace SingletonTransfer.Regularity.FacePartition

open ComplexPartition LocalVertices VertexRefinement WeightedKernel

universe u v w z t s

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type w}
  [∀ i, Fintype (V i)] {J : Type v} [Fintype J] {W : J → Type z}
  [∀ j, Fintype (W j)] {Host : Type t} [Fintype Host] [DecidableEq Host]
  {Outside : Type s} [Fintype Outside] {a b : ℕ → ℕ} {T n r c : ℕ}

/-- Actual bounded lower-face decoding repairs the raw upper-face patch,
with a loss independent of the raw alphabet and final class count. -/
theorem fixedHostState_step_raw_face_repair
    (P : Labeling V (r + 1) a) (A : FacePartition (r + 2) I V)
    (hCapture : A.CapturesHierarchy P) (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hn : 0 < n) (hI : 0 < Fintype.card I) (hsize : ∀ i, Fintype.card (V i) = n)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (outside : Finset Host → Outside) (Q : Labeling W (r + 1) b)
    (decodeTop : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) b → Fin T)
    (L' : Finset (Sigma V) → Fin T)
    (hNew : ∀ (D : Face (r + 1) J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decodeTop D (ofAssignment (Q.restrict D.val) y))
    {ν : ℝ} (hlower : mass (hostEdgeWeight (r + 1))
      (changedLabels (A.rawFaceHostSource hA hT) L') ≤ ν)
    (H : Finset Host → Fin c) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    FixedHostState.Step (hostEdgeWeight (r + 2))
      (FixedHostState.ofPartition (patchHostHierarchyPartition (k := r + 2) oldι outside P) H)
      (FixedHostState.ofPartition raw H)
      (FixedHostState.ofPartition (patchHostHierarchyPartition (k := r + 2) newι raw Q) H)
      (2 * c * (((r + 2 : ℕ) : ℝ) * ν +
        ((r + 2).choose 2 : ℝ) / (Fintype.card I : ℝ))) := by
  intro newι raw
  let decode := fun y : Σ e : Face (r + 2) J, ComplexPartition.Profile e.val (r + 1) b =>
    A.parentRawFaceProfileDecoder τ decodeTop (raw ∅) y.1 y.2
  apply fixedHostState_step_of_source_repair (r + 2)
    (patchHostHierarchyPartition (k := r + 2) oldι outside P) raw
    (patchHostHierarchyPartition (k := r + 2) newι raw Q) (Sum.elim id decode) H
  · exact patchHostHierarchyPartition_factors_of_captures oldι outside P A hCapture (by omega)
  · exact A.parent_raw_face_profile_decoder_mass_le hA hT hn hI hsize τ ι hι oldι
      outside Q decodeTop L' hNew hlower

/-- Half the alphabet-independent raw gain survives the actual lower-rank
repair. Every potential uses the same original source and host measure. -/
theorem strict_host_gain_after_raw_face_repair
    (P : Labeling V (r + 1) a) (A : FacePartition (r + 2) I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T)
    (hn : 0 < n) (hI : 0 < Fintype.card I)
    (hcollision : 2 * (r + 2).choose 2 ≤ Fintype.card I)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (outside : Finset Host → Outside) (Q : Labeling W (r + 1) b)
    (decodeTop : ∀ D : Face (r + 1) J, ComplexPartition.Profile D.val (r + 1) b → Fin T)
    (L' : Finset (Sigma V) → Fin T)
    (hNew : ∀ (D : Face (r + 1) J) (y : LocalVertices W D.val),
      L' ((toEdge y).image (vertexMap τ ι)) = decodeTop D (ofAssignment (Q.restrict D.val) y))
    {ν δ : ℝ} (hlower : mass (hostEdgeWeight (r + 1))
      (changedLabels (A.rawFaceHostSource hA hT) L') ≤ ν)
    (H : Finset Host → Fin c) (hN : 0 < Fintype.card Host)
    (hretained : (1 / 2 : ℝ) * Fintype.card Host ≤ Fintype.card (Sigma V))
    (hgap : δ ^ 2 * Fintype.card (Face (r + 2) I) <
      A.familyEnergy (fun j e => labelCell (hostFaceSource (fun E => H (E.image oldι)) e) j) -
        hierarchyColourEnergy (k := r + 2) P (hostFaceSource (fun E => H (E.image oldι))))
    (hbudget : 2 * c * (((r + 2 : ℕ) : ℝ) * ν +
      ((r + 2).choose 2 : ℝ) / (Fintype.card I : ℝ)) ≤
        δ ^ 2 * (1 / 2 : ℝ) ^ (r + 4)) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    partitionColourEnergy (hostEdgeWeight (r + 2))
        (patchHostHierarchyPartition (k := r + 2) oldι outside P) H +
      δ ^ 2 * (1 / 2 : ℝ) ^ (r + 4) <
        partitionColourEnergy (hostEdgeWeight (r + 2))
          (patchHostHierarchyPartition (k := r + 2) newι raw Q) H := by
  intro newι raw
  have hgain := partitionColourEnergy_host_rank_gain_of_half_retention
    (k := r + 2) (h := n) (c := c) (a := a) oldι outside H
    P A (by omega) hsize hI hcollision hn hN hretained hgap
  let decode := fun y : Σ e : Face (r + 2) J, ComplexPartition.Profile e.val (r + 1) b =>
    A.parentRawFaceProfileDecoder τ decodeTop (raw ∅) y.1 y.2
  have hrepair := partitionColourEnergy_host_le_of_same_source_decoder_error (r + 2)
    raw (patchHostHierarchyPartition (k := r + 2) newι raw Q) (Sum.elim id decode) H
    (A.parent_raw_face_profile_decoder_mass_le hA hT hn hI hsize τ ι hι oldι
      outside Q decodeTop L' hNew hlower)
  simp only [Fintype.card_fin] at hrepair
  have hhalf : δ ^ 2 * (1 / 2 : ℝ) ^ (r + 2 + 1) =
      2 * (δ ^ 2 * (1 / 2 : ℝ) ^ (r + 4)) := by
    rw [show r + 4 = (r + 2 + 1) + 1 by omega, pow_succ]
    ring
  rw [hhalf] at hgain
  linarith only [hgain, hrepair, hbudget]

end SingletonTransfer.Regularity.FacePartition
