module

public import SingletonTransfer.Palette.HigherFacePruning
public import SingletonTransfer.Weighted.CliqueMarginals
public import SingletonTransfer.Reduced.SamplingBasic

/-! # Exact type marginals are preserved by actual bounded-alphabet pruning -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v}

def cliqueTuples (P : FacePalette k A C) (T : ℕ) : Finset (Fin T → A) := by
  classical
  exact Finset.univ.filter (fun t => Function.Injective t ∧ P.IsClique (KGraph.tupleEdge t))

@[simp] theorem mem_cliqueTuples (P : FacePalette k A C) (t : Fin T → A) :
    t ∈ P.cliqueTuples T ↔ Function.Injective t ∧ P.IsClique (KGraph.tupleEdge t) := by
  classical
  simp only [cliqueTuples, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cliqueTuples_comp (P : FacePalette k A C) (σ : Equiv.Perm (Fin T))
    (t : Fin T → A) (ht : t ∈ P.cliqueTuples T) : t ∘ σ ∈ P.cliqueTuples T := by
  obtain ⟨hinj, hclique⟩ := (mem_cliqueTuples P t).mp ht
  apply (mem_cliqueTuples P _).mpr
  rw [KGraph.tupleEdge_comp_perm]
  exact ⟨hinj.comp σ.injective, hclique⟩

/-- An actual tuple distribution, whose support has consistent complete face
profiles, with the required uniform marginal at every ordered position. -/
def UniformCliqueMarginals (P : FacePalette k A C) (T : ℕ) : Prop :=
  ∃ ν : (Fin T → A) → ℝ, Palette.IsProbabilityWeight ν ∧
    (∀ t, ν t ≠ 0 → t ∈ P.cliqueTuples T) ∧
    ∀ i a, (∑ t, if t i = a then ν t else 0) = uniformWeight A a

theorem uniformCliqueMarginals_of_fixedSuccess [Nonempty A] (P : FacePalette k A C)
    (hT : 0 < T) (i : Fin T)
    (hgood : ∀ a : A, 1 - 1 / (T : ℝ) < fixedSuccess (uniformWeight A) (P.cliqueTuples T) i a) :
    P.UniformCliqueMarginals T := by
  obtain ⟨ν, hν, hsupp, hmarg⟩ := exists_exact_marginals hT isProbabilityWeight_uniformWeight
    (P.cliqueTuples T) (P.cliqueTuples_comp) i (fun a _ => hgood a)
  refine ⟨ν, hν, fun t ht => by_contra fun hnot => ht (hsupp t hnot), ?_⟩
  intro j a
  convert hmarg j a using 1
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> rfl

theorem cliqueTuples_pruned [∀ J, Nonempty (C J)] (P : FacePalette k A C) :
    (P.pruned T).cliqueTuples T = P.cliqueTuples T := by
  ext t
  rw [mem_cliqueTuples, mem_cliqueTuples]
  by_cases ht : Function.Injective t
  · simp only [ht, true_and]
    exact P.pruned_clique_iff T ⟨KGraph.tupleEdge t, KGraph.tupleEdge_card t ht⟩
  · simp only [ht, false_and]

theorem UniformCliqueMarginals.pruned [∀ J, Nonempty (C J)] {P : FacePalette k A C}
    (h : P.UniformCliqueMarginals T) : (P.pruned T).UniformCliqueMarginals T := by
  obtain ⟨ν, hν, hsupp, hmarg⟩ := h
  refine ⟨ν, hν, ?_, hmarg⟩
  intro t ht
  rw [cliqueTuples_pruned]
  exact hsupp t ht

end SingletonTransfer.FacePalette
