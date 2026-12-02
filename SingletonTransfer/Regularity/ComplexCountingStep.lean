module

public import SingletonTransfer.Regularity.ComplexDomains
public import SingletonTransfer.Regularity.FiberFaceTests

/-!
# A genuine one-face counting step

Fixing the outside vertices turns every remaining proper-overlap condition
into an actual face-intersection test. The local discrepancy estimate can
therefore be summed over all outside assignments. No test-representability
or sampling assumption remains in this finite counting step.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {k : ℕ}

/-- A local discrepancy estimate, summed over the actual outside fibers. -/
theorem globalDomain_insert_discrepancy_le
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (e : Face k I) (hk : 0 < k)
    (hH : ∀ Y ∈ H, ¬ e.val ⊆ Y)
    (Ω : Finset (LocalVertices V e.val))
    (hΩ : ∀ b : LocalVertices V (Finset.univ \ e.val),
      fiber (globalDomain R H) e.val b ⊆ Ω)
    {d δ : ℝ}
    (hreg : DiscrepancyOn (R e.val) Ω (FacePartition.FaceTest 1 e) d δ) :
    |((globalDomain R (insert e.val H)).card : ℝ) -
      d * (globalDomain R H).card| ≤
      δ * (Ω.card : ℝ) *
        (Fintype.card (LocalVertices V (Finset.univ \ e.val)) : ℝ) := by
  have heq :
      ((globalDomain R (insert e.val H)).card : ℝ) -
          d * (globalDomain R H).card =
        ∑ b : LocalVertices V (Finset.univ \ e.val),
          discrepancy (R e.val) (fiber (globalDomain R H) e.val b) d := by
    rw [← sum_cast_card_fiber (globalDomain R (insert e.val H)) e.val,
      ← sum_cast_card_fiber (globalDomain R H) e.val,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [fiber_globalDomain_insert, discrepancy]
  rw [heq]
  calc
    _ ≤ ∑ b : LocalVertices V (Finset.univ \ e.val),
        |discrepancy (R e.val) (fiber (globalDomain R H) e.val b) d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : LocalVertices V (Finset.univ \ e.val), δ * (Ω.card : ℝ) := by
      apply Finset.sum_le_sum
      intro b _
      exact hreg _ (fiber_globalDomain_isFaceTest e hk R H hH b) (hΩ b)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- An absolute error bound using the full crossing vertex product. -/
theorem globalDomain_insert_discrepancy_le_full
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (e : Face k I) (hk : 0 < k)
    (hH : ∀ Y ∈ H, ¬ e.val ⊆ Y)
    (Ω : Finset (LocalVertices V e.val))
    (hΩ : ∀ b : LocalVertices V (Finset.univ \ e.val),
      fiber (globalDomain R H) e.val b ⊆ Ω)
    {d δ : ℝ} (hδ : 0 ≤ δ)
    (hreg : DiscrepancyOn (R e.val) Ω (FacePartition.FaceTest 1 e) d δ) :
    |((globalDomain R (insert e.val H)).card : ℝ) -
      d * (globalDomain R H).card| ≤ δ * (Fintype.card (∀ i, V i) : ℝ) := by
  apply (globalDomain_insert_discrepancy_le R H e hk hH Ω hΩ hreg).trans
  have hcard : (Ω.card : ℝ) ≤ Fintype.card (LocalVertices V e.val) := by
    exact_mod_cast Finset.card_le_univ Ω
  rw [card_global_eq_mul (V := V) e.val, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hδ)
    (Nat.cast_nonneg _)

/-- Removing a largest face from a downward-closed complex gives the
required one-step estimate at its actual lower domain. -/
theorem erase_max_discrepancy_le
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (hclosed : DownClosed H)
    {X : Finset I} (hX : X ∈ H) (hpos : 0 < X.card)
    (hmax : ∀ Y ∈ H, Y.card ≤ X.card)
    {d δ : ℝ} (hδ : 0 ≤ δ)
    (hreg : DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) d δ) :
    |((globalDomain R H).card : ℝ) -
      d * (globalDomain R (H.erase X)).card| ≤
        δ * (Fintype.card (∀ i, V i) : ℝ) := by
  have h := globalDomain_insert_discrepancy_le_full R (H.erase X)
    (⟨X, rfl⟩ : Face X.card I) hpos
    (fun _ hY => not_subset_of_max_card_mem_erase H X hmax hY)
    (lowerDomain R X) (hclosed.fiber_erase_subset_lowerDomain R hX) hδ hreg
  simpa only [Finset.insert_erase hX] using h

end SingletonTransfer.Regularity.PartiteComplex
