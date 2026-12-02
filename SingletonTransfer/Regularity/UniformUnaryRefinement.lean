module

public import SingletonTransfer.Regularity.UnaryHierarchyBase
public import SingletonTransfer.Regularity.SelectedHierarchyRelations

/-!
# A uniform actual unary base for every later target alphabet

Arbitrary old unary labels are first absorbed into the actual child vertex
classes. The child-count bound precedes both a later divisibility request
and an arbitrary class-order schedule. On those same child classes every
target alphabet with one unary label has a concrete perfectly balanced,
regular and equitable rank-one base, with exact old-label decoding.

Higher target alphabets are unrestricted here, since the constructed base
only has rank one. This theorem does not assert a higher-rank regularity
conclusion at those later alphabets.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ParentBlocks

open scoped BigOperators
open ComplexPartition PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {h : ℕ}

/-- The monochromatic actual child classes support every target alphabet
whose unary alphabet is one. The decoder has exactly zero actual error. -/
theorem exists_exact_unary_base_for_alphabet
    (P₀ : Labeling V 1 a)
    (P : ∀ i, InitialVertexPartition ∅ (P₀.unaryColour i) h)
    (b : ℕ → ℕ) (hb1 : b 1 = 1) :
    ∃ (Q : Labeling (VertexClass P) 1 b)
      (D : ∀ Y : ↥(completeFaces (I := Index P) 1),
        Profile Y.val 1 b → Fin (a Y.val.card)),
      (∀ q δ, RegularCells Q q δ) ∧ EquitableCells Q ∧
      (∀ δ, ApproxEquitableCells Q δ) ∧ BalancedProfiles Q 0 ∧
      (∀ d : Profile (Index P) 1 a,
        Q.Refines (P₀.parentPullback (parent P) (coordinateEmbedding P) d)) ∧
      (∀ (d : Profile (Index P) 1 a) Y x,
        (P₀.parentPullback (parent P) (coordinateEmbedding P) d).label Y x =
          D Y (ofAssignment (Q.restrict Y.val) x)) ∧
      (∀ (d : Profile (Index P) 1 a) Y,
        changedLabels
          ((P₀.parentPullback (parent P) (coordinateEmbedding P) d).label Y)
          (fun x => D Y (ofAssignment (Q.restrict Y.val) x)) = ∅) := by
  let Q := Labeling.rankOne (VertexClass P) hb1
  let D : ∀ Y : ↥(completeFaces (I := Index P) 1),
      Profile Y.val 1 b → Fin (a Y.val.card) :=
    fun Y _ => unaryProfile (fun j : Index P => (P j.1).colour j.2) Y
  refine ⟨Q, D, fun q δ => RegularCells.of_rank_le_one Q q δ le_rfl,
    EquitableCells.of_rank_le_one Q le_rfl, ?_, balancedProfiles_rankOne Q hb1,
    ?_, ?_, ?_⟩
  · intro δ p X hX
    have h := ((mem_completeFaces 1 X.val).mp X.property).2
    omega
  · intro d Y x y _
    rw [unary_pullback_label, unary_pullback_label]
  · intro d Y x
    exact unary_pullback_label P₀ P d Y x
  · intro d Y
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_changedLabels _ _ _).mp hx (unary_pullback_label P₀ P d Y x)

/-- A bounded actual monochromatic vertex refinement closes the unary base.
The common child-count bound is fixed before the later divisibility and
order requests; all old unary labels and actual vertex data come last.
Each later alphabet with unary size one receives its own exact decoded
rank-one hierarchy on these same child classes. -/
theorem exists_uniform_exact_unary_refinement
    (p c : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K T : ℕ, 0 < K ∧ 0 < T ∧
      ∀ D : ℕ, 0 < D → ∀ order : ℕ → ℕ,
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∀ (I : Type u) [Fintype I], Fintype.card I ≤ p →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ a : ℕ → ℕ, a 1 ≤ c → ∀ P₀ : Labeling V 1 a,
                ∃ P : ∀ i, InitialVertexPartition ∅ (P₀.unaryColour i)
                    (initialBlockSize n K D),
                  (∀ i, 1 ≤ (P i).count ∧ (P i).count ≤ 2 * K) ∧
                  Fintype.card (Index P) ≤ T ∧ Function.Surjective (parent P) ∧
                  (∀ j, Fintype.card (VertexClass P j) = initialBlockSize n K D) ∧
                  0 < initialBlockSize n K D ∧ D ∣ initialBlockSize n K D ∧
                  order (Fintype.card (Index P)) ≤ initialBlockSize n K D ∧
                  Function.Injective (VertexRefinement.vertexMap
                    (parent P) (coordinateEmbedding P)) ∧
                  (∀ j x, P₀.unaryColour (parent P j) (coordinateEmbedding P j x) =
                    (P j.1).colour j.2) ∧
                  (∀ i, (VertexRefinement.parentVertices
                    (W := VertexClass P) (parent P) i).card + (P i).exceptional.card = n) ∧
                  Fintype.card (Sigma (VertexClass P)) +
                    (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                  ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                    ρ * Fintype.card (Sigma V) ∧
                  ∀ (b : ℕ → ℕ), b 1 = 1 →
                    ∃ (Q : Labeling (VertexClass P) 1 b)
                      (decode : ∀ Y : ↥(completeFaces (I := Index P) 1),
                        Profile Y.val 1 b → Fin (a Y.val.card)),
                      (∀ q δ, RegularCells Q q δ) ∧ EquitableCells Q ∧
                      (∀ δ, ApproxEquitableCells Q δ) ∧ BalancedProfiles Q 0 ∧
                      (∀ d : Profile (Index P) 1 a,
                        Q.Refines (P₀.parentPullback (parent P) (coordinateEmbedding P) d)) ∧
                      (∀ (d : Profile (Index P) 1 a) Y x,
                        (P₀.parentPullback (parent P) (coordinateEmbedding P) d).label Y x =
                          decode Y (ofAssignment (Q.restrict Y.val) x)) ∧
                      (∀ (d : Profile (Index P) 1 a) Y,
                        changedLabels
                          ((P₀.parentPullback (parent P) (coordinateEmbedding P) d).label Y)
                          (fun x => decode Y (ofAssignment (Q.restrict Y.val) x)) = ∅) := by
  obtain ⟨K, T, hK, hT, hparams⟩ := exists_uniform_parent_blocks.{u, v, 0} p c hρ
  refine ⟨K, T, hK, hT, ?_⟩
  intro D hD order
  obtain ⟨N, hN, hblocks⟩ := hparams D hD order
  refine ⟨N, hN, ?_⟩
  intro n hn I instI hI V instV hsize a ha P₀
  obtain ⟨P, hcounts, hcount, hsurj, hsize', hpos, hdiv, horder, hinj,
      hcolours, hparent, hvolume, hdiscard⟩ :=
    hblocks n hn I hI V hsize (Fin (a 1)) (by simpa only [Fintype.card_fin] using ha)
      P₀.unaryColour
  exact ⟨P, hcounts, hcount, hsurj, hsize', hpos, hdiv, horder, hinj,
    hcolours, hparent, hvolume, hdiscard,
    fun b hb1 => exists_exact_unary_base_for_alphabet P₀ P b hb1⟩

end SingletonTransfer.Regularity.ParentBlocks
