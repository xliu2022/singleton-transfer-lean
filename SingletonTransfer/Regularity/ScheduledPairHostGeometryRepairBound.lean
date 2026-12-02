module

public import SingletonTransfer.Regularity.PairHostGeometryRepair
public import SingletonTransfer.Regularity.GeneralRawPairHierarchyRepair

/-!
# An actual bounded raw repair of a bundled pair geometry

The output pair alphabet and child-count bound precede the requested
class-order divisor. The input cutoff then precedes every actual host,
geometry and bounded raw face partition. The same constructed geometry
has a genuine nested vertex embedding, real local discard budget, root
unary preservation, and fixed-original-source Step and gain conclusions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition LocalVertices
open ParentBlocks

universe u v z

attribute [local instance] Classical.propDecidable

private theorem scheduledRepairBound_rawPairSource_decidableEq_irrel
    {I : Type*} [LinearOrder I] {V : I → Type*} {T : ℕ}
    (d₁ d₂ : DecidableEq (Sigma V)) (A : FacePartition 3 I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T) :
    @rawPairHostSource I _ V T d₁ A hA hT = @rawPairHostSource I _ V T d₂ A hA hT := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  cases h
  rfl

/-- The existing actual rank-two constructor supplies a bounded geometric
repair, before any actual host and raw input are supplied. All source,
capture and retention conclusions concern this same returned geometry. -/
theorem exists_scheduled_raw_repair_bound
    (m Mold T b : ℕ) (hm : 0 < m) (hT : 0 < T)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t)
    (η : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    {ε ξ : ℝ} (hε : 0 < ε ∧ ε < 1) (hξ : 0 < ξ) :
    ∃ Mnew : ℕ, 0 < Mnew ∧ ∃ U : ℕ, 0 < U ∧
      ∀ D : ℕ, 0 < D → ∃ N : ℕ, 0 < N ∧
        ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
          (S : PairHostGeometry.{u, v} Host),
          Fintype.card S.Index = m → S.alphabet = Mold →
          Fintype.card S.Outside ≤ b → N ≤ S.order →
          ∀ (A : FacePartition 3 S.Index S.Vertex) (_hA : ∀ X, A.size X ≤ T),
            ∃ Q : PairHostGeometry.{u, v} Host,
              Q.alphabet = Mnew ∧ D ∣ Q.order ∧ m ≤ Fintype.card Q.Index ∧
              Q.complexity ≤ max U (max Mnew (b + m.choose 3 * T ^ 3)) ∧
              Q.Good (q Mnew (Fintype.card Q.Index)) (η Mnew (Fintype.card Q.Index)) (1 / 2) ∧
              (∃ κ : Sigma Q.Vertex ↪ Sigma S.Vertex,
                Q.embedding = κ.trans S.embedding ∧
                ((embeddingDiscard κ).card : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex)) ∧
              (∀ (C : Type z) (f : Host → C), S.CapturesRoot f → Q.CapturesRoot f) ∧
              (∀ ρ : ℝ, S.DiscardBudget ρ → Q.DiscardBudget (ρ + ε)) ∧
              ∀ (c : ℕ) (H : Finset Host → Fin c),
                (A.CapturesHierarchy S.hierarchy →
                  FixedHostState.Step (hostEdgeWeight 3) (S.toState H)
                    (FixedHostState.ofPartition (S.rawPartition A) H) (Q.toState H)
                    (6 * c * ξ + 12 * c / (m : ℝ))) ∧
                ∀ (ρ δ : ℝ), 3 ≤ m → 0 < Fintype.card Host → ρ ≤ 1 →
                  S.DiscardBudget ρ →
                  δ ^ 2 * Fintype.card (Face 3 S.Index) <
                    A.familyEnergy (fun j e => labelCell
                      (hostFaceSource (fun E => H (E.image S.embedding)) e) j) -
                      hierarchyColourEnergy (k := 3) S.hierarchy
                        (hostFaceSource (fun E => H (E.image S.embedding))) →
                  6 * c * ξ + 12 * c / (m : ℝ) ≤
                    (δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3) / 2 →
                  (S.toState H).energy (hostEdgeWeight 3) +
                      (δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3) / 2 <
                    (Q.toState H).energy (hostEdgeWeight 3) := by
  obtain ⟨Mnew, hMnew, _hMmin, _hMdiv, hconstruct⟩ :=
    exists_general_raw_pair_hierarchy_repair_before_errors.{0, u}
      m T 1 1 (rankTwoAlphabet Mold) hm hT (by decide) hε hξ
  obtain ⟨U, hU, hUconstruct⟩ := hconstruct (η Mnew) (fun _ => 1 / 2) (q Mnew)
    (hη Mnew) (by intro t; constructor <;> norm_num) (hq Mnew)
  refine ⟨Mnew, hMnew, U, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNconstruct⟩ := hUconstruct D hD
  refine ⟨N, hN, ?_⟩
  intro Host instHost instHostDecEq S hcard halphabet houtside hn A hA
  subst Mold
  let e := ordinalIndexEquiv hcard
  obtain ⟨a, h, C, P, Q, decode, L', unary, _hC, hh, hdiv, hclass,
      hcount, hsurj, hinj, hvolume, hdiscard, _hretpos, _hunary, _hcapture,
      hreg, heq, happ, hbalance, hfull, hne, _herror, hdecode, _houtside, htotal⟩ :=
    hNconstruct S.order hn S.Index hcard S.Vertex S.class_card
      (S.hierarchy.truncate (by decide : 1 ≤ 2)) A hA
  let : LinearOrder (ParentBlocks.Index P) := finiteIndexLinearOrder (ParentBlocks.Index P)
  let τ : ParentBlocks.Index P → S.Index := fun j => e (parent P j)
  have hIndex : Fintype.card S.Index ≤ Fintype.card (ParentBlocks.Index P) :=
    Fintype.card_le_of_surjective τ hsurj
  have hJ : 0 < Fintype.card (ParentBlocks.Index P) := S.index_pos.trans_le hIndex
  let R := S.repair A Mnew h hMnew hh hJ hclass τ (coordinateEmbedding P) hinj Q
  have hcomplex := S.complexity_repair_le A Mnew h hMnew hh hJ hclass
    τ (coordinateEmbedding P) hinj Q hA hcount
  have hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma S.Vertex) : ℝ) ^ 2 ≤
        ξ + 1 / (Fintype.card S.Index : ℝ) := by
    rw [hcard]
    convert htotal using 1
    apply congrArg (fun f : Finset (Sigma S.Vertex) → Fin T =>
      2 * ((changedLabels f L').card : ℝ) /
        (Fintype.card (Sigma S.Vertex) : ℝ) ^ 2)
    exact scheduledRepairBound_rawPairSource_decidableEq_irrel _ _ A hA hT
  have hNew : ∀ (F : Face 2 (ParentBlocks.Index P)) (y : LocalVertices (VertexClass P) F.val),
      L' ((toEdge y).image (vertexMap τ (coordinateEmbedding P))) =
        decode F (Q.topLabel F y) := by
    intro F y
    convert hdecode F y using 1
    apply congrArg L'
    ext x
    simp only [Finset.mem_image]
    rfl
  refine ⟨R, rfl, hdiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change m ≤ Fintype.card (ParentBlocks.Index P)
    simpa only [hcard] using hIndex
  · exact hcomplex.trans (max_le_max le_rfl (max_le_max le_rfl
      (Nat.add_le_add houtside (by rw [hcard]))))
  · exact ⟨hreg, heq, happ, hbalance, hfull, hne⟩
  · change ∃ κ : Sigma (VertexClass P) ↪ Sigma S.Vertex,
        (vertexEmbedding τ (coordinateEmbedding P) hinj).trans S.embedding =
          κ.trans S.embedding ∧
        ((embeddingDiscard κ).card : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex)
    refine ⟨vertexEmbedding τ (coordinateEmbedding P) hinj, rfl, ?_⟩
    rw [S.local_discard_card_of_volume τ (coordinateEmbedding P) hinj hvolume]
    exact hdiscard
  · intro C f hf
    exact S.capturesRoot_repair A Mnew h hMnew hh hJ hclass
      τ (coordinateEmbedding P) hinj Q f hf
  · intro ρ hρ
    exact S.discardBudget_repair A Mnew h hMnew hh hJ hclass
      τ (coordinateEmbedding P) hinj Q hε.1.le hρ hvolume hdiscard
  · intro c H
    constructor
    · intro hCapture
      have hs := S.fixedHostState_step_repair A Mnew h hMnew hh hJ hclass
        τ (coordinateEmbedding P) hinj Q hCapture hA hT decode L' hNew hpair H
      simpa only [hcard] using hs
    · intro ρ δ hm3 hHost hρ hSdiscard hgap hbudget
      have hi3 : 3 ≤ Fintype.card S.Index := by simpa only [hcard] using hm3
      have hbudget' : 6 * c * ξ + 12 * c / (Fintype.card S.Index : ℝ) ≤
          (δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3) / 2 := by
        simpa only [hcard] using hbudget
      exact S.strict_gain_repair A Mnew h hMnew hh hJ hclass
        τ (coordinateEmbedding P) hinj Q hA hT hi3 decode L' hNew hpair
        H hHost hρ hSdiscard hgap hbudget'

end SingletonTransfer.Regularity.PairHostGeometry
