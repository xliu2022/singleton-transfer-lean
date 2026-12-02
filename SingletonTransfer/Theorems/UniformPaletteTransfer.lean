module

public import SingletonTransfer.Theorems.UniformObstruction
public import SingletonTransfer.Theorems.RootClassCapacity
public import SingletonTransfer.Weighted.SelectorParametersComputable

/-!
# The polynomial identity for face-palette capacities

Forbidding the computed single graph, in all vertex orders, has exactly the
original root-class palette capacity. The root-capacity theorem then gives
the polynomial transformation of the input face-palette capacity. This is
an unconditional capacity statement. Identifying these capacities with the
standard uniform Turán densities is a separate interface theorem.
-/

@[expose] public section

namespace SingletonTransfer.UniformPaletteTransfer

open Palette

universe u v w

variable {k h q : ℕ} {ι : Type u} {V : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Every original root-class palette avoids all orderings of the output graph. -/
theorem graph_deficient_of_rootClass (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {C : Type w} [Fintype C] [DecidableEq C] (P : Palette k C)
    (hP : RootClass (FaceFamily.palette F) q P) :
    Deficient (FaceFamily.palette (fun _ : Unit => graph F hF hsize hk hq)) P := by
  apply (FaceFamily.deficient_iff_no_colouring_any_order _ P).mpr
  intro _ o
  exact graph_not_faceColouring_any_order F hF hsize hk hq P hP o

/-- A palette avoiding every ordered output colouring lies below the
original root-class capacity. -/
theorem lagrangian_le_rootCapacity_of_graph_deficient
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {C : Type w} [Fintype C] (P : Palette k C)
    (hP : Deficient (FaceFamily.palette (fun _ : Unit => graph F hF hsize hk hq)) P) :
    lagrangian P ≤ rootClassCapacity (FaceFamily.palette F) q := by
  by_contra hle
  exact FaceFamily.not_colouring_of_deficient
    (fun _ : Unit => graph F hF hsize hk hq) hP ()
    (graph_faceColouring_of_capacity_lt F hF hsize hk hq P (lt_of_not_ge hle))

/-- The complete deficient face-palette capacity of the actual single
output graph is the root-class capacity of the original input family. -/
theorem deficientCapacity_graph_eq_rootClassCapacity
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    deficientCapacity (FaceFamily.palette (fun _ : Unit => graph F hF hsize hk hq)) =
      rootClassCapacity (FaceFamily.palette F) q := by
  apply le_antisymm
  · apply FinitePalette.capacity_le (deficientModels_nonempty _
      (FaceFamily.palette_tuples_nonempty _ (fun _ => graph_edges_nonempty F hF hsize hk hq)))
    intro P hP
    exact lagrangian_le_rootCapacity_of_graph_deficient F hF hsize hk hq P.palette hP
  · apply FinitePalette.capacity_le
      (rootModels_nonempty (FaceFamily.palette F) q (FaceFamily.palette_tuples_nonempty F hF))
    intro P hP
    exact lagrangian_le_deficientCapacity (graph_deficient_of_rootClass F hF hsize hk hq P.palette hP)

/-- The polynomial transfer holds for the genuine face-palette capacities
of the input family and the actual computed single output. -/
theorem deficientCapacity_graph_eq_phi
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    deficientCapacity (FaceFamily.palette (fun _ : Unit => graph F hF hsize hk hq)) =
      phi q k (deficientCapacity (FaceFamily.palette F)) := by
  rw [deficientCapacity_graph_eq_rootClassCapacity F hF hsize hk hq]
  exact rootClassCapacity_eq_phi (FaceFamily.palette F) q
    (SelectorParameters.q_pos hk hq) (by omega) (FaceFamily.palette_tuples_nonempty F hF)

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
/-- The largest number of ambient faces in an input graph, with the
harmless arity bound included in the same computable integer. -/
def colourBound (k : ℕ) (V : ι → Type v) [∀ i, Fintype (V i)] : ℕ :=
  max k (Finset.univ.sup (fun i => (Fintype.card (V i)).choose (k - 1)))

omit [∀ i, DecidableEq (V i)] in
/-- Because the nonempty family has edges, the arity maximum adds no extra
colours to the actual largest input face palette. -/
theorem colourBound_eq_sup (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    colourBound k V = Finset.univ.sup (fun i => (Fintype.card (V i)).choose (k - 1)) :=
  max_eq_right (arity_le_face_bound F hF
    (fun i => Finset.le_sup (f := fun i => (Fintype.card (V i)).choose (k - 1))
      (Finset.mem_univ i)))

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
/-- The original parameter formula evaluated at the actual face-colour bound. -/
def computedThreshold (k : ℕ) (V : ι → Type v) [∀ i, Fintype (V i)] : ℕ :=
  SelectorParameters.computedQ k (colourBound k V)

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
theorem computedThreshold_eq (k : ℕ) (V : ι → Type v) [∀ i, Fintype (V i)] :
    computedThreshold k V = SelectorParameters.Q k (colourBound k V) :=
  SelectorParameters.computedQ_eq k _

omit [∀ i, DecidableEq (V i)] in
theorem computedThreshold_eq_original (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    computedThreshold k V =
      SelectorParameters.Q k (Finset.univ.sup (fun i => (Fintype.card (V i)).choose (k - 1))) := by
  rw [computedThreshold_eq, colourBound_eq_sup F hF]

/-- The output order with its face-colour bound computed from the input. -/
def effectiveOrder (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : computedThreshold k V ≤ q) : ℕ :=
  order (q := q) F hF
    (fun i => (Finset.le_sup (f := fun i => (Fintype.card (V i)).choose (k - 1))
      (Finset.mem_univ i)).trans (le_max_right k _))
    hk (by simpa only [computedThreshold_eq, colourBound] using hq)

/-- The finite input family supplies its own face-colour bound and threshold. -/
def effectiveGraph (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : computedThreshold k V ≤ q) :
    KGraph k (Fin (effectiveOrder F hF hk q hq)) :=
  graph (q := q) F hF
    (fun i => (Finset.le_sup (f := fun i => (Fintype.card (V i)).choose (k - 1))
      (Finset.mem_univ i)).trans (le_max_right k _))
    hk (by simpa only [computedThreshold_eq, colourBound] using hq)

theorem effectiveGraph_edges_nonempty (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k V ≤ q) :
    (effectiveGraph F hF hk q hq).edges.Nonempty :=
  graph_edges_nonempty F hF _ hk _

/-- The computed input bounds give the same root-capacity identity. -/
theorem deficientCapacity_effectiveGraph_eq_rootClassCapacity
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : computedThreshold k V ≤ q) :
    deficientCapacity (FaceFamily.palette (fun _ : Unit => effectiveGraph F hF hk q hq)) =
      rootClassCapacity (FaceFamily.palette F) q :=
  deficientCapacity_graph_eq_rootClassCapacity F hF _ hk _

/-- The polynomial face-palette identity with every numerical bound computed
from the supplied finite family. -/
theorem deficientCapacity_effectiveGraph_eq_phi (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k V ≤ q) :
    deficientCapacity (FaceFamily.palette (fun _ : Unit => effectiveGraph F hF hk q hq)) =
      phi q k (deficientCapacity (FaceFamily.palette F)) :=
  deficientCapacity_graph_eq_phi F hF _ hk _

theorem effectiveGraph_not_faceColouring_any_order (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k V ≤ q)
    {C : Type w} [Fintype C] [DecidableEq C] (P : Palette k C)
    (hP : RootClass (FaceFamily.palette F) q P) :
    ∀ o : LinearOrder (Fin (effectiveOrder F hF hk q hq)),
      letI : LinearOrder (Fin (effectiveOrder F hF hk q hq)) := o
      ¬ Nonempty (KGraph.FaceColouring (effectiveGraph F hF hk q hq) P) :=
  graph_not_faceColouring_any_order F hF _ hk _ P hP

theorem effectiveGraph_faceColouring_of_capacity_lt (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k V ≤ q)
    {C : Type w} [Fintype C] (P : Palette k C)
    (hdense : rootClassCapacity (FaceFamily.palette F) q < lagrangian P) :
    Nonempty (KGraph.FaceColouring (effectiveGraph F hF hk q hq) P) :=
  graph_faceColouring_of_capacity_lt F hF _ hk _ P hdense

/-- The computed output's finite structural and palette-capacity properties. -/
theorem effective_uniform_palette_transfer (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k V ≤ q) :
    let H := effectiveGraph F hF hk q hq
    H.edges.Nonempty ∧
      deficientCapacity (FaceFamily.palette (fun _ : Unit => H)) =
        phi q k (deficientCapacity (FaceFamily.palette F)) ∧
      KGraph.rootFaceDichotomy F H q ∧
      (∀ {C : Type w} [Fintype C] [DecidableEq C] (P : Palette k C),
        RootClass (FaceFamily.palette F) q P →
          ∀ o : LinearOrder (Fin (effectiveOrder F hF hk q hq)),
            letI : LinearOrder (Fin (effectiveOrder F hF hk q hq)) := o
            ¬ Nonempty (KGraph.FaceColouring H P)) ∧
      (∀ {C : Type w} [Fintype C] (P : Palette k C),
        rootClassCapacity (FaceFamily.palette F) q < lagrangian P →
          Nonempty (KGraph.FaceColouring H P)) := by
  refine ⟨effectiveGraph_edges_nonempty F hF hk q hq,
    deficientCapacity_effectiveGraph_eq_phi F hF hk q hq,
    graph_dichotomy F hF _ hk _, ?_, ?_⟩
  · intro C _ _ P hP
    exact effectiveGraph_not_faceColouring_any_order F hF hk q hq P hP
  · intro C _ P hdense
    exact effectiveGraph_faceColouring_of_capacity_lt F hF hk q hq P hdense

end SingletonTransfer.UniformPaletteTransfer
