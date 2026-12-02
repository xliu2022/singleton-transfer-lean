module

public import SingletonTransfer.Regularity.ScheduledRankTwoApproximation
public import SingletonTransfer.Regularity.FiniteHostState
public import SingletonTransfer.Regularity.HostPartitionEnergy
public import SingletonTransfer.Regularity.HostRetentionChain

/-!
# Actual pair geometries inside one fixed original host

The retained class system, its actual hierarchy and its outside partition
are stored together. The source is supplied only to the derived numerical
state, so it remains literally the same original source at every stage.
Parent indices and partition labels are finite small types; vertex classes
and the original host may live in arbitrary universes.

Regularity and error schedules remain predicates on this genuine geometric
data. A child repair retains the old raw partition outside the new geometry,
and root unary constancy and actual discarded-vertex budgets are preserved
by the real nested vertex embeddings.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel

universe u v z

attribute [local instance] Classical.propDecidable

/-- A real retained pair hierarchy and its patch representation in Host. -/
structure PairHostGeometry (Host : Type v) where
  Index : Type
  [indexFintype : Fintype Index]
  [indexOrder : LinearOrder Index]
  Vertex : Index → Type u
  [vertexFintype : ∀ i, Fintype (Vertex i)]
  order : ℕ
  order_pos : 0 < order
  index_pos : 0 < Fintype.card Index
  class_card : ∀ i, Fintype.card (Vertex i) = order
  alphabet : ℕ
  alphabet_pos : 0 < alphabet
  hierarchy : Labeling Vertex 2 (rankTwoAlphabet alphabet)
  embedding : Sigma Vertex ↪ Host
  Outside : Type
  [outsideFintype : Fintype Outside]
  outside : Finset Host → Outside

attribute [instance] PairHostGeometry.indexFintype PairHostGeometry.indexOrder
  PairHostGeometry.vertexFintype PairHostGeometry.outsideFintype

namespace PairHostGeometry

variable {Host : Type v} [Fintype Host] [DecidableEq Host]

/-- The numerical geometry bounds the index, pair and outside alphabets. -/
def complexity (S : PairHostGeometry.{u, v} Host) : ℕ :=
  max (Fintype.card S.Index) (max S.alphabet (Fintype.card S.Outside))

omit [Fintype Host] [DecidableEq Host] in
theorem index_card_le_complexity (S : PairHostGeometry.{u, v} Host) :
    Fintype.card S.Index ≤ S.complexity := Nat.le_max_left _ _

omit [Fintype Host] [DecidableEq Host] in
theorem alphabet_le_complexity (S : PairHostGeometry.{u, v} Host) :
    S.alphabet ≤ S.complexity :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

omit [Fintype Host] [DecidableEq Host] in
theorem outside_card_le_complexity (S : PairHostGeometry.{u, v} Host) :
    Fintype.card S.Outside ≤ S.complexity :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

omit [Fintype Host] [DecidableEq Host] in
/-- The actual retained volume is the number of equal classes times their order. -/
theorem total_card (S : PairHostGeometry.{u, v} Host) :
    Fintype.card (Sigma S.Vertex) = Fintype.card S.Index * S.order := by
  rw [Fintype.card_sigma]
  simp only [S.class_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

omit [DecidableEq Host] in
/-- A genuine positive class system forces the original host to be nonempty. -/
theorem host_card_pos (S : PairHostGeometry.{u, v} Host) :
    0 < Fintype.card Host := by
  have hret : 0 < Fintype.card (Sigma S.Vertex) := by
    rw [S.total_card]
    exact Nat.mul_pos S.index_pos S.order_pos
  exact hret.trans_le (Fintype.card_le_of_injective S.embedding S.embedding.injective)

/-- The actual represented triple partition, with the outside labels retained. -/
def partition (S : PairHostGeometry.{u, v} Host) :=
  patchHostHierarchyPartition (k := 3) S.embedding S.outside S.hierarchy

/-- Encode the actual partition while keeping precisely the supplied H. -/
def toState (S : PairHostGeometry.{u, v} Host) {c : ℕ}
    (H : Finset Host → Fin c) : FixedHostState (Finset Host) c :=
  FixedHostState.ofPartition S.partition H

omit [Fintype Host] in
@[simp] theorem toState_source (S : PairHostGeometry.{u, v} Host) {c : ℕ}
    (H : Finset Host → Fin c) : (S.toState H).source = H := rfl

/-- The numerical and actual geometric energies agree exactly. -/
theorem energy_toState (S : PairHostGeometry.{u, v} Host) {c : ℕ}
    (H : Finset Host → Fin c) :
    (S.toState H).energy (hostEdgeWeight 3) =
      partitionColourEnergy (hostEdgeWeight 3) S.partition H :=
  FixedHostState.energy_ofPartition (hostEdgeWeight 3) S.partition H

/-- Every actual geometry has the same original-source energy capacity. -/
theorem energy_mem_Icc (S : PairHostGeometry.{u, v} Host) {c : ℕ}
    (H : Finset Host → Fin c) :
    (S.toState H).energy (hostEdgeWeight 3) ∈ Set.Icc (0 : ℝ) c :=
  FixedHostState.energy_mem_Icc (hostEdgeWeight_nonneg 3)
    (sum_hostEdgeWeight_le_one 3) (S.toState H)

/-- The regular, equitable and balanced properties required at this stage. -/
def Good (S : PairHostGeometry.{u, v} Host) (q : ℕ) (η σ : ℝ) : Prop :=
  RegularCells S.hierarchy (fun _ => q) (fun _ => η) ∧
    EquitableCells S.hierarchy ∧
    ApproxEquitableCells S.hierarchy (fun _ => η) ∧
    BalancedProfiles S.hierarchy σ ∧
    (∀ p : Profile S.Index 2 (rankTwoAlphabet S.alphabet),
      (fiber S.hierarchy p).Nonempty) ∧
    ∀ e j, (labelCell (S.hierarchy.topLabel e) j).Nonempty

/-- Every retained class has one original unary colour. -/
def CapturesRoot (S : PairHostGeometry.{u, v} Host) {C : Type z}
    (f : Host → C) : Prop :=
  ∀ i (x y : S.Vertex i), f (S.embedding ⟨i, x⟩) = f (S.embedding ⟨i, y⟩)

/-- This budget concerns exactly the original vertices outside the embedding. -/
def DiscardBudget (S : PairHostGeometry.{u, v} Host) (ρ : ℝ) : Prop :=
  ((embeddingDiscard S.embedding).card : ℝ) ≤ ρ * Fintype.card Host

omit [DecidableEq Host] in
/-- Enlarging the scalar budget keeps the same actual discarded set. -/
theorem DiscardBudget.mono {S : PairHostGeometry.{u, v} Host} {ρ σ : ℝ}
    (hρ : S.DiscardBudget ρ) (hρσ : ρ ≤ σ) : S.DiscardBudget σ :=
  hρ.trans (mul_le_mul_of_nonneg_right hρσ (Nat.cast_nonneg _))

omit [DecidableEq Host] in
/-- An actual discarded-vertex budget gives the original-host retention floor. -/
theorem retained_card_ge (S : PairHostGeometry.{u, v} Host) {ρ : ℝ}
    (hρ : S.DiscardBudget ρ) :
    (1 - ρ) * Fintype.card Host ≤ (Fintype.card (Sigma S.Vertex) : ℝ) := by
  have hpartition : ((embeddingDiscard S.embedding).card : ℝ) +
      Fintype.card (Sigma S.Vertex) = Fintype.card Host := by
    exact_mod_cast card_embeddingDiscard_add_retained S.embedding
  change ((embeddingDiscard S.embedding).card : ℝ) ≤ ρ * Fintype.card Host at hρ
  linarith

/-- The actual old raw face partition on the same original host. -/
def rawPartition (S : PairHostGeometry.{u, v} Host)
    (A : FacePartition 3 S.Index S.Vertex) :=
  patchHostFacePartition S.embedding S.outside A.profile

variable (S : PairHostGeometry.{u, v} Host)
  (A : FacePartition 3 S.Index S.Vertex)
  {J : Type} [Fintype J] [LinearOrder J] {W : J → Type u}
  [∀ j, Fintype (W j)]
  (M h : ℕ) (hM : 0 < M) (hh : 0 < h) (hJ : 0 < Fintype.card J)
  (hsize : ∀ j, Fintype.card (W j) = h)
  (τ : J → S.Index) (ι : ∀ j, W j ↪ S.Vertex (τ j))
  (hinj : Function.Injective (vertexMap τ ι))
  (Q : Labeling W 2 (rankTwoAlphabet M))

/-- The repaired geometry uses the actual child embedding and keeps the
whole actual old raw patch outside its new triple assignments. -/
def repair : PairHostGeometry.{u, v} Host where
  Index := J
  Vertex := W
  order := h
  order_pos := hh
  index_pos := hJ
  class_card := hsize
  alphabet := M
  alphabet_pos := hM
  hierarchy := Q
  embedding := (vertexEmbedding τ ι hinj).trans S.embedding
  Outside := S.Outside ⊕ (Σ e : Face 3 S.Index, A.Profile e)
  outside := S.rawPartition A

omit [Fintype Host] in
/-- Root unary capture follows from actual child containment in old classes. -/
theorem capturesRoot_repair {C : Type z} (f : Host → C) (hf : S.CapturesRoot f) :
    (S.repair A M h hM hh hJ hsize τ ι hinj Q).CapturesRoot f := by
  intro j x y
  exact hf (τ j) (ι j x) (ι j y)

omit [Fintype Host] in
/-- A surjective actual parent map prevents the number of classes decreasing. -/
theorem index_card_le_repair (hsurj : Function.Surjective τ) :
    Fintype.card S.Index ≤
      Fintype.card (S.repair A M h hM hh hJ hsize τ ι hinj Q).Index :=
  Fintype.card_le_of_surjective τ hsurj

/-- Original discarded vertices have the exact new disjoint-union description. -/
theorem discard_repair :
    embeddingDiscard (S.repair A M h hM hh hJ hsize τ ι hinj Q).embedding =
      embeddingDiscard S.embedding ∪
        (embeddingDiscard (vertexEmbedding τ ι hinj)).image S.embedding := by
  convert embeddingDiscard_comp S.embedding (vertexEmbedding τ ι hinj) using 1
  all_goals
    ext x
    first | rfl | simp only [Finset.mem_union, Finset.mem_image]

omit [LinearOrder J] in
/-- No original discarded vertex can be charged again by the new child step. -/
theorem disjoint_discard_repair :
    Disjoint (embeddingDiscard S.embedding)
      ((embeddingDiscard (vertexEmbedding τ ι hinj)).image S.embedding) := by
  convert disjoint_embeddingDiscard_image S.embedding (vertexEmbedding τ ι hinj) using 1
  ext x
  simp only [Finset.mem_image]

omit [Fintype Host] [DecidableEq Host] [LinearOrder J] in
/-- The actual local exceptional count is the new discarded-vertex count. -/
theorem local_discard_card_of_volume {e : ℕ}
    (hvolume : Fintype.card (Sigma W) + e = Fintype.card (Sigma S.Vertex)) :
    (embeddingDiscard (vertexEmbedding τ ι hinj)).card = e := by
  have hpartition := card_embeddingDiscard_add_retained (vertexEmbedding τ ι hinj)
  omega

/-- The old original-host budget and actual new local exceptional count add. -/
theorem discardBudget_repair {ρ ε : ℝ} (hε : 0 ≤ ε)
    (hold : S.DiscardBudget ρ) {e : ℕ}
    (hvolume : Fintype.card (Sigma W) + e = Fintype.card (Sigma S.Vertex))
    (hlocal : (e : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex)) :
    (S.repair A M h hM hh hJ hsize τ ι hinj Q).DiscardBudget (ρ + ε) := by
  apply card_embeddingDiscard_comp_le S.embedding (vertexEmbedding τ ι hinj) hε hold
  rw [S.local_discard_card_of_volume τ ι hinj hvolume]
  exact hlocal

omit [DecidableEq Host] [LinearOrder J] in
include τ ι hinj in
/-- The new actual retained vertices satisfy the cumulative original-host floor. -/
theorem retained_card_repair_ge {ρ ε : ℝ} (hε : 0 ≤ ε)
    (hold : S.DiscardBudget ρ) {e : ℕ}
    (hvolume : Fintype.card (Sigma W) + e = Fintype.card (Sigma S.Vertex))
    (hlocal : (e : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex)) :
    (1 - (ρ + ε)) * Fintype.card Host ≤ (Fintype.card (Sigma W) : ℝ) := by
  apply retained_card_comp_ge S.embedding (vertexEmbedding τ ι hinj) hε hold
  rw [S.local_discard_card_of_volume τ ι hinj hvolume]
  exact hlocal

end PairHostGeometry

end SingletonTransfer.Regularity
