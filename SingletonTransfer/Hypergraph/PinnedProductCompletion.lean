module

public import SingletonTransfer.Hypergraph.PinnedLocalCompletion
public import SingletonTransfer.Hypergraph.CategoricalProduct
public import SingletonTransfer.Weighted.PinnedConditionalProduct
public import SingletonTransfer.Weighted.ProductMeanLoss
public import SingletonTransfer.Weighted.TwoPositionFill

/-! # Actual completion laws in a product when the two reserved pins differ in coordinate -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset PrescribedInjection WeightedKernel Reduced.Sampling KGraph
open scoped BigOperators

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def completionRelation (G : I → KGraph k X) (pins : Fin k ↪ I × X)
    (p q : Fin k) (b : Tail pins (twoRest p q)) (x y : I → X) : Prop :=
  ∀ i, (G i).pinnedCompletionRelation (values pins i) p q (b i) (x i) (y i)

theorem exists_completion_laws (G : I → KGraph k X) {r : ℝ}
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hn : k ≤ Fintype.card X)
    (pins : Fin k ↪ I × X) (p q : Fin k)
    (hpq : (pins p).1 ≠ (pins q).1) (b : Tail pins (twoRest p q)) :
    ∃ μ ν : (I → X) → ℝ, Palette.IsProbabilityWeight μ ∧ Palette.IsProbabilityWeight ν ∧
      WeightedChannel.MixingCoupling μ ν (completionRelation G pins p q b) (3 * r) ∧
      (∀ f : (I → X) → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        mean (conditionalWeight pins p (twoRest p q) b) f ≤ mean μ f + r) ∧
      (∀ f : (I → X) → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        mean (conditionalWeight pins q (twoRest p q) b) f ≤ mean ν f + r) := by
  classical
  have hne : p ≠ q := fun h => hpq (congrArg (fun j => (pins j).1) h)
  have hlocal (i : I) := exists_pinned_local_completion (G i) (hG i) hr hr3 hn
    (values pins i) p q hne (by
      rintro ⟨hp, hq⟩
      exact hpq (((mem_positions pins i p).mp hp).trans ((mem_positions pins i q).mp hq).symm)) (b i)
  choose μ ν hμ hν hcoupling hp hq using hlocal
  refine ⟨piWeight μ, piWeight ν, isProbabilityWeight_pi hμ, isProbabilityWeight_pi hν,
    WeightedChannel.MixingCoupling.pi hμ hν hcoupling, ?_, ?_⟩
  · intro f hf
    have h := mean_pi_le_of_unit_tests
      (fun i => conditionalLaw (values pins i) p (twoRest p q) (b i)) μ
      (fun i => conditionalLaw_probability (values pins i) (by simpa using hn)
        p (twoRest p q) (left_not_mem_twoRest p q) (b i)) hμ
      (fun i => if q ∈ positions pins i then r else 0) hp f hf
    have hsum : (∑ i, if q ∈ positions pins i then r else 0) = r := by
      simp only [mem_positions]
      simp
    simpa only [hsum, conditionalWeight] using h
  · intro f hf
    have h := mean_pi_le_of_unit_tests
      (fun i => conditionalLaw (values pins i) q (twoRest p q) (b i)) ν
      (fun i => conditionalLaw_probability (values pins i) (by simpa using hn)
        q (twoRest p q) (right_not_mem_twoRest p q) (b i)) hν
      (fun i => if p ∈ positions pins i then r else 0) hq f hf
    have hsum : (∑ i, if p ∈ positions pins i then r else 0) = r := by
      simp only [mem_positions]
      simp
    simpa only [hsum, conditionalWeight] using h

variable [Nonempty I]

theorem fillTwo_completion_edge (G : I → KGraph k X) (pins : Fin k ↪ I × X)
    (p q : Fin k) (hpq : p ≠ q) (b : Tail pins (twoRest p q)) (x y : I → X)
    (hxy : completionRelation G pins p q b x y) :
    tupleEdge (fillTwo p q (readTailPoint pins (twoRest p q) b) x y) ∈ (KGraph.pi G).edges := by
  apply (KGraph.mem_tupleEdge_pi G _).mpr
  intro i
  have he : (fun j => fillTwo p q (readTailPoint pins (twoRest p q) b) x y j i) =
      fillTwo p q (readRetained (values pins i) (twoRest p q) (b i)) (x i) (y i) :=
    fillTwo_comp (fun z : I → X => z i) p q _ x y
  rw [he]
  change univ.image _ ∈ (G i).edges
  rw [image_fillTwo hpq]
  exact hxy i

theorem independent_completion_cross {G : I → KGraph k X} {U : Finset (I → X)}
    (hU : (KGraph.pi G).Independent U) (pins : Fin k ↪ I × X)
    (p q : Fin k) (hpq : p ≠ q) (b : Tail pins (twoRest p q))
    (hb : ∀ j : twoRest p q, readTailPoint pins (twoRest p q) b j ∈ U)
    (x y : I → X) (hx : x ∈ U) (hy : y ∈ U) : ¬ completionRelation G pins p q b x y := by
  intro hxy
  apply hU _ (fillTwo_completion_edge G pins p q hpq b x y hxy)
  intro z hz
  have he : tupleEdge (fillTwo p q (readTailPoint pins (twoRest p q) b) x y) =
      insert x (insert y (univ.image (readTailPoint pins (twoRest p q) b))) :=
    image_fillTwo hpq _ x y
  rw [he] at hz
  obtain rfl | hz := mem_insert.mp hz
  · exact hx
  obtain rfl | hz := mem_insert.mp hz
  · exact hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  exact hb j

end SingletonTransfer.PinnedProduct
