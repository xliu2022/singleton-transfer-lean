module

public import SingletonTransfer.Palette.CoordinateRectangleLoss
public import SingletonTransfer.Palette.RootLabelTemplate
public import SingletonTransfer.Palette.RootForcing

/-!
# Actual fixed-link majorants

A prescribed coordinate section can be completed according to an actual
pair relation. Its exact mass bounds both the original degree and the
missing mass on every retained rectangle.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {q : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

def fixedLinkTemplate (s : Fin 3) (x : V) (R : Finset (Fin 2 → V)) : Palette 3 V :=
  ⟨Finset.univ.filter fun t => t s ≠ x ∨ Fin.removeNth s t ∈ R⟩

@[simp] theorem mem_fixedLinkTemplate (s : Fin 3) (x : V) (R : Finset (Fin 2 → V))
    (t : Fin 3 → V) :
    t ∈ (fixedLinkTemplate s x R).tuples ↔ t s ≠ x ∨ Fin.removeNth s t ∈ R := by
  simp only [fixedLinkTemplate, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem insertNth_mem_fixedLinkTemplate (s : Fin 3) (x : V)
    (R : Finset (Fin 2 → V)) (t : Fin 2 → V) :
    Fin.insertNth s x t ∈ (fixedLinkTemplate s x R).tuples ↔ t ∈ R := by
  change (_ ∈ Finset.univ.filter _) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.insertNth_apply_same, ne_eq, not_true_eq_false, Fin.removeNth_insertNth, false_or]

theorem subset_fixedLinkTemplate (P : Palette 3 V) (s : Fin 3) (x : V)
    (R : Finset (Fin 2 → V))
    (hlink : ∀ t : Fin 2 → V, Fin.insertNth s x t ∈ P.tuples → t ∈ R) :
    P.tuples ⊆ (fixedLinkTemplate s x R).tuples := by
  intro t ht
  apply (mem_fixedLinkTemplate s x R t).mpr
  by_cases hx : t s = x
  · right
    apply hlink
    rw [← hx, Fin.insertNth_removeNth]
    simpa only [Function.update_eq_self] using ht
  · exact Or.inl hx

theorem conditionalDegree_fixedLinkTemplate (s : Fin 3) (x : V)
    (R : Finset (Fin 2 → V)) (μ : V → ℝ) :
    conditionalDegree (fixedLinkTemplate s x R) μ s x =
      mass (piWeight (fun _ : Fin 2 => μ)) R := by
  rw [conditionalDegree_eq_section]
  have he (t : Fin 2 → V) :
      (if Fin.insertNth s x t ∈ (fixedLinkTemplate s x R).tuples then ∏ i, μ (t i) else 0) =
        if t ∈ R then ∏ i, μ (t i) else 0 :=
    if_congr (insertNth_mem_fixedLinkTemplate s x R t) rfl rfl
  simp_rw [he]
  simp only [mass, piWeight]
  exact (Finset.sum_filter _ _).symm.trans (by simp)

/-- Root labels determine the exact available pair relation at a formal
root, independently of the label of the prescribed original color. -/
def rootAvailablePairs (P : Palette 3 V) (ρ : V → Option (Fin q))
    (s : Fin 3) (i : Fin q) : Finset (Fin 2 → V) :=
  Finset.univ.filter fun t => Fin.insertNth s (Sum.inr i) (rootLabellingMap ρ ∘ t) ∈
    ((P.induce (rootDataColors ρ)).rootExtension q).tuples

@[simp] theorem mem_rootAvailablePairs (P : Palette 3 V) (ρ : V → Option (Fin q))
    (s : Fin 3) (i : Fin q) (t : Fin 2 → V) :
    t ∈ rootAvailablePairs P ρ s i ↔
      DistinctRoots (rootLabellingMap ρ ∘ t) ∧
        ∀ j, ρ (t j) ≠ some i := by
  rw [rootAvailablePairs, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mem_rootExtension_insertNth_root_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  exact not_congr (rootLabellingMap_eq_inr_iff ρ (t j) i)

theorem mass_rootAvailablePairs (P : Palette 3 V) (ρ : V → Option (Fin q))
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (s : Fin 3) (i : Fin q) :
    mass (piWeight (fun _ : Fin 2 => μ)) (rootAvailablePairs P ρ s i) =
      rootLinkAvailable (rootBlockMass μ ρ) i := by
  have hpush := sum_prod_pushWeight_mul (rootLabellingMap ρ) μ
    (fun t : Fin 2 → rootDataColors ρ ⊕ Fin q =>
      if Fin.insertNth s (Sum.inr i) t ∈ ((P.induce (rootDataColors ρ)).rootExtension q).tuples
        then (1 : ℝ) else 0)
  have he : mass (piWeight (fun _ : Fin 2 => μ)) (rootAvailablePairs P ρ s i) =
      conditionalDegree ((P.induce (rootDataColors ρ)).rootExtension q)
        (pushWeight (rootLabellingMap ρ) μ) s (Sum.inr i) := by
    rw [conditionalDegree_eq_section]
    simp only [mul_ite, mul_one, mul_zero] at hpush
    simp only [mass, rootAvailablePairs, Finset.sum_filter, piWeight]
    convert hpush.symm using 1
    congr 1
    funext t
    exact ite_cond_congr rfl
  rw [he, conditionalDegree_rootExtension_root _ (hμ.pushWeight (rootLabellingMap ρ))]
  simp only [rootLinkAvailable, pushWeight_rootLabellingMap_root]

theorem link_subset_rootAvailablePairs (P : Palette 3 V) (ρ : V → Option (Fin q))
    (hρ : NoRepeatedRootLabels P ρ) (s : Fin 3) (x : V) (i : Fin q)
    (havoid : ∀ y, ρ y = some i → ¬ P.Cooccurs x y)
    (t : Fin 2 → V) (ht : Fin.insertNth s x t ∈ P.tuples) :
    t ∈ rootAvailablePairs P ρ s i := by
  apply (mem_rootAvailablePairs P ρ s i t).mpr
  constructor
  · intro j l a hj hl
    apply s.succAbove_right_injective
    apply hρ _ ht (s.succAbove j) (s.succAbove l) a
    · simpa only [Fin.insertNth_apply_succAbove] using
        (rootLabellingMap_eq_inr_iff ρ (t j) a).mp hj
    · simpa only [Fin.insertNth_apply_succAbove] using
        (rootLabellingMap_eq_inr_iff ρ (t l) a).mp hl
  · intro j hj
    apply havoid (t j) hj
    exact ⟨_, ht, s, s.succAbove j, Ne.symm (s.succAbove_ne j),
      by simp only [Fin.insertNth_apply_same], by simp only [Fin.insertNth_apply_succAbove]⟩

/-- Every data square is included in the formal-root pair relation. -/
theorem data_pair_mem_rootAvailablePairs (P : Palette 3 V) (ρ : V → Option (Fin q))
    (s : Fin 3) (i : Fin q) {y z : V} (hy : ρ y = none) (hz : ρ z = none) :
    ![y, z] ∈ rootAvailablePairs P ρ s i := by
  apply (mem_rootAvailablePairs P ρ s i ![y, z]).mpr
  have hnone (j : Fin 2) : ρ (![y, z] j) = none := by fin_cases j <;> assumption
  constructor
  · intro j l a hj _
    have h := (rootLabellingMap_eq_inr_iff ρ (![y, z] j) a).mp hj
    rw [hnone j] at h
    cases h
  · intro j
    rw [hnone j]
    simp

end SingletonTransfer.Palette
