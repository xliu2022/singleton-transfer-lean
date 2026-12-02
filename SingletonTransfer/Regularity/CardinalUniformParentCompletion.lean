module

public import SingletonTransfer.Regularity.ParentHierarchyCompletionInputs
public import SingletonTransfer.Regularity.CardinalUniformSelectedHierarchyCompletion

/-!
# Parent hierarchy completion before the child index type

The parent map may identify distinct child indices. On parent-crossing faces
we transport every old label and its regularity through the actual coordinate
embeddings. All other faces are completed by the full hierarchy construction.
The same output has global regularity, approximate equitability, profile
balance, and exact refinement of the old hierarchy with constant collision
defaults. The old crossing labels are retained pointwise.

The boundary-volume ratios and the stronger old-hierarchy regularity are
explicit hypotheses. They are not consequences of arbitrary vertex splitting.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v w z

attribute [local instance] Classical.propDecidable

local instance cardinalUniformParentCompletionDecEq (A : Type*) : DecidableEq A := Classical.decEq A

/-- Choose the completion tolerances and child-order cutoff before the actual
child index type of cardinality at most `t`, and before every parent host,
parent map, coordinate embedding and template. Actual slicing
with source errors `δ j * α j` gives the selected input tolerance `δ j`.
The construction fills every collision face and preserves all crossing labels. -/
theorem exists_cardinal_uniform_parent_hierarchy_completion_bound
    (t s : ℕ) (a : ℕ → ℕ) (q : ℕ)
    (η : ℕ → ℝ) (hs : 1 ≤ s) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) (hq : 0 < q)
    (hη : ∀ j ∈ Finset.Icc 2 s, 0 < η j)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ δ : ℕ → ℝ, (∀ j ∈ Finset.Icc 2 s, 0 < δ j ∧ δ j ≤ η j) ∧
      ∃ N : ℕ, 0 < N ∧
        ∀ (J : Type u) [Fintype J] [LinearOrder J], Fintype.card J ≤ t →
        ∀ n : ℕ, N ≤ n →
        ∀ (I : Type w) [Fintype I] [LinearOrder I]
          (V : I → Type z) [∀ i, Fintype (V i)]
          (W : J → Type v) [∀ j, Fintype (W j)] [∀ j, Nonempty (W j)],
          (∀ j, Fintype.card (W j) = n) →
          ∀ (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
            (d : Profile J s a) (p₀ : Profile I s a) (α : ℕ → ℝ),
            (∀ j ∈ Finset.Icc 2 s, 0 < α j ∧ α j ≤ 1) →
            ∀ P : Labeling V s a, RegularCells P (fun _ => q) (fun j => δ j * α j) →
              (∀ (p : Profile J s a) (X : Finset J)
                (hX : Set.InjOn τ (↑X : Set J)), 2 ≤ X.card → X.card ≤ s →
                (lowerDomain (relation (P.parentPullback τ ι d) p) X).Nonempty →
                α X.card *
                  ((lowerDomain (relation P (profileOnParent τ X hX p p₀))
                    (X.image τ)).card : ℝ) ≤
                  (lowerDomain (relation (P.parentPullback τ ι d) p) X).card) →
              ∃ Q : Labeling W s a,
                RegularCells Q (fun _ => q) η ∧ ApproxEquitableCells Q η ∧
                BalancedProfiles Q σ ∧ Q.Refines (P.parentPullback τ ι d) ∧
                Q.AgreesOnFaces (P.parentPullback τ ι d) (parentCrossingFamily τ) ∧
                (∀ p : Profile J s a, (fiber Q p).Nonempty) := by
  obtain ⟨δ, hδ, N, hN, hcomplete⟩ :=
    exists_cardinal_uniform_selected_hierarchy_completion_tolerances.{u, v}
      t s a q η hs ha1 ha hq hη hσ hσ1
  refine ⟨δ, hδ, N, hN, ?_⟩
  intro J _ _ hJ n hn I instI instOrderI V instV W instW instNonemptyW hsize
    τ ι d p₀ α hα P hP hvolume
  have hpartial := hP.parentPullback_on_crossing τ ι d p₀ α
    (fun j hj hjs => mul_nonneg (hδ j (Finset.mem_Icc.mpr ⟨hj, hjs⟩)).1.le
      (hα j (Finset.mem_Icc.mpr ⟨hj, hjs⟩)).1.le)
    (fun j hj hjs => (hα j (Finset.mem_Icc.mpr ⟨hj, hjs⟩)).1)
    (fun j hj hjs => (hα j (Finset.mem_Icc.mpr ⟨hj, hjs⟩)).2) hvolume
  have hselected : RegularCellsOn (P.parentPullback τ ι d) (parentCrossingFamily τ)
      (fun _ => q) δ := by
    intro p X hX hX2 hXs hΩ
    have ht := hpartial p X hX hX2 hXs hΩ
    have hαne : α X.card ≠ 0 :=
      ne_of_gt (hα X.card (Finset.mem_Icc.mpr ⟨hX2, hXs⟩)).1
    simpa only [mul_div_cancel_right₀ _ hαne] using ht
  obtain ⟨Q, hQreg, hQeq, hQbalance, hQT⟩ := hcomplete J hJ n hn W hsize
    (parentCrossingFamily τ) (parentCrossingFamily_downClosed τ)
    (P.parentPullback τ ι d) hselected
  exact ⟨Q, hQreg, hQeq, hQbalance, hQT.refines_parentPullback P τ ι d,
    hQT, fun p => hQbalance.fiber_nonempty hσ1 p⟩

end SingletonTransfer.Regularity.ComplexPartition
