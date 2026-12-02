module

public import SingletonTransfer.Density.ThreeTestClassification
public import SingletonTransfer.Density.EmptyTests
public import SingletonTransfer.Density.SingletonTests
public import SingletonTransfer.Density.FullFaceZero
public import SingletonTransfer.Density.TestFamilyTransport
public import SingletonTransfer.Theorems.OrdinaryEffectiveTransfer
public import SingletonTransfer.Theorems.UniformRankThreeTransfer
public import SingletonTransfer.Theorems.EffectiveVertexPairTransfer
public import SingletonTransfer.Theorems.EffectiveCherryTransfer
public import SingletonTransfer.Theorems.GeneralEffectiveRationalSingleton

/-!
# An executable transfer for every three-coordinate test system

The finite classification selects exactly the transformation in Table 1.
The common threshold is a maximum of four existing computable bounds.
Every branch returns the full edge set on a finite ordinal; the ordinary
branch uses the explicit encoding of its original product vertex type.
-/

@[expose] public section

namespace SingletonTransfer.ThreeTestTransfer

open Finset TestSystem KGraph

universe u

noncomputable def transform (c : ThreeType) (q : ℕ) (a : ℝ) : ℝ :=
  match c with
  | .empty | .oneVertex | .allVertices | .vertexPair => phi q 3 a
  | .twoVertices | .onePair | .cherry => psi q a
  | .allPairs | .full => a

noncomputable def tableTransform (q : ℕ) (S : TestSystem 3) (a : ℝ) : ℝ :=
  transform (classifyThree S) q a

/-- This bound depends only on the finite input orders, and works for all
256 test systems at once. The vertex-pair bound also supplies the cherry
branch's ambient pair-colour bound. -/
def threshold {l : ℕ} (orders : Fin l → ℕ) : ℕ :=
  max (OrdinaryTransfer.computedThreshold 3 (fun a => Fin (orders a)))
    (max (UniformPaletteTransfer.computedThreshold 3 (fun a => Fin (orders a)))
      (max (VertexPairPaletteTransfer.computedThreshold (fun a => Fin (orders a)))
        (manuscriptRationalSingletonBound 3 orders)))

theorem ordinary_bound {l q : ℕ} {orders : Fin l → ℕ} (hq : threshold orders ≤ q) :
    OrdinaryTransfer.computedThreshold 3 (fun a => Fin (orders a)) ≤ q :=
  (le_max_left _ _).trans hq

theorem uniform_bound {l q : ℕ} {orders : Fin l → ℕ} (hq : threshold orders ≤ q) :
    UniformPaletteTransfer.computedThreshold 3 (fun a => Fin (orders a)) ≤ q :=
  (le_max_left _ _).trans ((le_max_right _ _).trans hq)

theorem pair_bound {l q : ℕ} {orders : Fin l → ℕ} (hq : threshold orders ≤ q) :
    VertexPairPaletteTransfer.computedThreshold (fun a => Fin (orders a)) ≤ q :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq))

theorem rational_bound {l q : ℕ} {orders : Fin l → ℕ} (hq : threshold orders ≤ q) :
    manuscriptRationalSingletonBound 3 orders ≤ q :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq))

/-- Relabel by the executable natural-number encoding, retaining every
vertex, including isolated vertices. -/
def encodeGraph {V : Type u} [Fintype V] [DecidableEq V] [Encodable V]
    (G : KGraph 3 V) : Σ n : ℕ, KGraph 3 (Fin n) :=
  ⟨Fintype.card V, G.relabel Encodable.fintypeEquivFin⟩

theorem encodeGraph_edges_nonempty {V : Type u} [Fintype V] [DecidableEq V] [Encodable V]
    (G : KGraph 3 V) (hG : G.edges.Nonempty) : (encodeGraph G).2.edges.Nonempty :=
  hG.image (fun e => e.image Encodable.fintypeEquivFin)

theorem density_encodeGraph {V : Type u} [Fintype V] [DecidableEq V] [Encodable V]
    (G : KGraph 3 V) (S : TestSystem 3) :
    TestDensity.density (fun _ : Unit => (encodeGraph G).2) S =
      TestDensity.density (fun _ : Unit => G) S :=
  TestDensity.density_relabel_source_eq (fun _ : Unit => G)
    (fun _ => Encodable.fintypeEquivFin) S

def singleEdge : KGraph 3 (Fin 3) where
  edges := {univ}
  uniform := by
    intro e he
    rw [mem_singleton] at he
    subst e
    simp

theorem singleEdge_edges_nonempty : singleEdge.edges.Nonempty :=
  singleton_nonempty _

theorem colour_bound_pos {l : ℕ} (orders : Fin l → ℕ) :
    1 ≤ VertexPairPaletteTransfer.colourBound (fun a => Fin (orders a)) := by
  unfold VertexPairPaletteTransfer.colourBound
  omega

theorem colour_size {l : ℕ} (orders : Fin l → ℕ) (a : Fin l) :
    (Fintype.card (Fin (orders a))).choose 2 ≤
      VertexPairPaletteTransfer.colourBound (fun b => Fin (orders b)) :=
  (Finset.le_sup (f := fun b => (Fintype.card (Fin (orders b))).choose 2)
    (mem_univ a)).trans (le_max_right 3 _)

/-- Dispatch on a finite test type. This is an ordinary executable
definition; all density statements occur only in its correctness proof. -/
def algorithmForType (c : ThreeType) {l q : ℕ} (hl : 0 < l)
    (orders : Fin l → ℕ) (F : ∀ a, KGraph 3 (Fin (orders a)))
    (hF : ∀ a, (F a).edges.Nonempty) (hq : threshold orders ≤ q) :
    Σ n : ℕ, KGraph 3 (Fin n) := by
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  exact match c with
  | .empty | .oneVertex => encodeGraph
      (OrdinaryTransfer.effectiveGraph F hF (by decide) q (ordinary_bound hq))
  | .allVertices => ⟨_, UniformPaletteTransfer.effectiveGraph F hF (by decide) q (uniform_bound hq)⟩
  | .vertexPair => ⟨_, VertexPairPaletteTransfer.computedGraph F hF q (pair_bound hq)⟩
  | .cherry => ⟨_, CherryTransfer.effectiveGraph F hF q
      (VertexPairPaletteTransfer.colourBound (fun a => Fin (orders a)))
      (colour_bound_pos orders) (pair_bound hq) (colour_size orders)⟩
  | .twoVertices | .onePair => rationalSingletonAlgorithm (by decide) hl orders F hF (rational_bound hq)
  | .allPairs | .full => ⟨3, singleEdge⟩

private theorem allVertices_representative :
    ThreeType.allVertices.representative = TestSystem.completeLayer 3 := by decide

private theorem vertexPair_representative :
    ThreeType.vertexPair.representative = VertexPairDensity.tests := by decide

private theorem allPairs_representative :
    ThreeType.allPairs.representative = TestSystem.layer 3 (3 - 1) := by decide

theorem algorithmForType_spec (c : ThreeType) {l q : ℕ} (hl : 0 < l)
    (orders : Fin l → ℕ) (F : ∀ a, KGraph 3 (Fin (orders a)))
    (hF : ∀ a, (F a).edges.Nonempty) (hq : threshold orders ≤ q) :
    let G := (algorithmForType c hl orders F hF hq).2
    G.edges.Nonempty ∧
      TestDensity.density (fun _ : Unit => G) c.representative =
        transform c q (TestDensity.density F c.representative) := by
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  cases c with
  | empty =>
    let H := OrdinaryTransfer.effectiveGraph F hF (by decide) q (ordinary_bound hq)
    have hH := OrdinaryTransfer.effectiveGraph_edges_nonempty F hF (by decide) q (ordinary_bound hq)
    refine ⟨encodeGraph_edges_nonempty H hH, ?_⟩
    change TestDensity.density (fun _ : Unit => (encodeGraph H).2) ∅ =
      phi q 3 (TestDensity.density F ∅)
    rw [density_encodeGraph, TestDensity.density_empty_eq_ordinary (fun _ => hH),
      TestDensity.density_empty_eq_ordinary hF]
    exact OrdinaryTransfer.density_effectiveGraph_eq F hF (by decide) q (ordinary_bound hq)
  | oneVertex =>
    let H := OrdinaryTransfer.effectiveGraph F hF (by decide) q (ordinary_bound hq)
    have hH := OrdinaryTransfer.effectiveGraph_edges_nonempty F hF (by decide) q (ordinary_bound hq)
    refine ⟨encodeGraph_edges_nonempty H hH, ?_⟩
    change TestDensity.density (fun _ : Unit => (encodeGraph H).2) (singletonCoordinate (0 : Fin 3)) =
      phi q 3 (TestDensity.density F (singletonCoordinate (0 : Fin 3)))
    rw [density_encodeGraph, TestDensity.density_singleton_eq_ordinary _ (fun _ => hH),
      TestDensity.density_singleton_eq_ordinary F hF]
    exact OrdinaryTransfer.density_effectiveGraph_eq F hF (by decide) q (ordinary_bound hq)
  | twoVertices =>
    have h := rationalSingletonAlgorithm_spec (by decide) hl orders F hF (rational_bound hq)
    exact ⟨h.1, h.2.2.1 ThreeType.twoVertices.representative (by decide)⟩
  | allVertices =>
    have h := UniformPaletteTransfer.effective_uniform_rankThree_transfer F hF q (uniform_bound hq)
    refine ⟨h.1, ?_⟩
    change TestDensity.density
      (fun _ : Unit => UniformPaletteTransfer.effectiveGraph F hF (by decide) q (uniform_bound hq))
      ThreeType.allVertices.representative = phi q 3 (TestDensity.density F ThreeType.allVertices.representative)
    rw [allVertices_representative]
    exact h.2.1
  | onePair =>
    have h := rationalSingletonAlgorithm_spec (by decide) hl orders F hF (rational_bound hq)
    exact ⟨h.1, h.2.2.1 ThreeType.onePair.representative (by decide)⟩
  | vertexPair =>
    have h := VertexPairPaletteTransfer.computedGraph_spec F hF q (pair_bound hq)
    refine ⟨h.1, ?_⟩
    change TestDensity.density
      (fun _ : Unit => VertexPairPaletteTransfer.computedGraph F hF q (pair_bound hq))
      ThreeType.vertexPair.representative = phi q 3 (TestDensity.density F ThreeType.vertexPair.representative)
    rw [vertexPair_representative]
    exact h.2.1
  | cherry =>
    have h := CherryTransfer.effectiveGraph_spec F hF q
      (VertexPairPaletteTransfer.colourBound (fun a => Fin (orders a)))
      (colour_bound_pos orders) (pair_bound hq) (colour_size orders)
    exact ⟨h.1, h.2.1⟩
  | allPairs =>
    refine ⟨singleEdge_edges_nonempty, ?_⟩
    change TestDensity.density (fun _ : Unit => singleEdge) ThreeType.allPairs.representative =
      TestDensity.density F ThreeType.allPairs.representative
    rw [allPairs_representative,
      TestDensity.density_fullFace_eq_zero _ (fun _ => singleEdge_edges_nonempty),
      TestDensity.density_fullFace_eq_zero F hF]
  | full =>
    refine ⟨singleEdge_edges_nonempty, ?_⟩
    change TestDensity.density (fun _ : Unit => singleEdge) ThreeType.full.representative =
      TestDensity.density F ThreeType.full.representative
    rw [TestDensity.density_eq_zero_of_full_mem _ (fun _ => singleEdge_edges_nonempty) (by decide),
      TestDensity.density_eq_zero_of_full_mem F hF (by decide)]

/-- An actual finite labelled three-graph for an arbitrary test system. -/
def algorithm (S : TestSystem 3) {l q : ℕ} (hl : 0 < l)
    (orders : Fin l → ℕ) (F : ∀ a, KGraph 3 (Fin (orders a)))
    (hF : ∀ a, (F a).edges.Nonempty) (hq : threshold orders ≤ q) :
    Σ n : ℕ, KGraph 3 (Fin n) :=
  algorithmForType (classifyThree S) hl orders F hF hq

/-- Table 1 for the actual returned graph, including redundant tests,
empty-coordinate tests and all coordinate permutations. -/
theorem algorithm_spec (S : TestSystem 3) {l q : ℕ} (hl : 0 < l)
    (orders : Fin l → ℕ) (F : ∀ a, KGraph 3 (Fin (orders a)))
    (hF : ∀ a, (F a).edges.Nonempty) (hq : threshold orders ≤ q) :
    let G := (algorithm S hl orders F hF hq).2
    G.edges.Nonempty ∧ TestDensity.density (fun _ : Unit => G) S =
      tableTransform q S (TestDensity.density F S) := by
  have h := algorithmForType_spec (classifyThree S) hl orders F hF hq
  refine ⟨h.1, ?_⟩
  rw [TestDensity.density_eq_threeRepresentative _ S,
    TestDensity.density_eq_threeRepresentative F S]
  exact h.2

end SingletonTransfer.ThreeTestTransfer
