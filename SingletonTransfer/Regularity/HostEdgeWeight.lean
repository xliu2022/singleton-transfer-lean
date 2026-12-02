module

public import SingletonTransfer.Regularity.HostSourceExtension
public import SingletonTransfer.Weighted.SelectorParameters

/-!
# Fixed original-host weights for actual unordered edge sets

An unordered k-set has mass k! / N^k and all other finite sets have mass
zero. This subprobability weight uses the original vertex count N and is
independent of all later child systems. Exact extension counts therefore
give precisely the host normalization needed by a common-domain potential.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open FacePartition

universe u v w z

attribute [local instance] Classical.propDecidable

variable {A : Type u} [Fintype A]

/-- Original-host tuple normalization, represented on unordered sets. -/
def hostEdgeWeight (k : ℕ) (E : Finset A) : ℝ :=
  if E.card = k then (k.factorial : ℝ) / (Fintype.card A : ℝ) ^ k else 0

theorem hostEdgeWeight_nonneg (k : ℕ) (E : Finset A) : 0 ≤ hostEdgeWeight k E := by
  unfold hostEdgeWeight
  split_ifs <;> positivity

/-- The total mass is the proportion of injective ordered host tuples. -/
theorem sum_hostEdgeWeight (k : ℕ) :
    (∑ E : Finset A, hostEdgeWeight k E) =
      (k.factorial : ℝ) * (Fintype.card A).choose k / (Fintype.card A : ℝ) ^ k := by
  have hsets : (Finset.univ.filter fun E : Finset A => E.card = k) =
      (Finset.univ : Finset A).powersetCard k := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
  unfold hostEdgeWeight
  rw [← Finset.sum_filter, hsets, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- The fixed-domain capacity does not grow with the number of child classes. -/
theorem sum_hostEdgeWeight_le_one (k : ℕ) :
    (∑ E : Finset A, hostEdgeWeight k E) ≤ 1 := by
  rw [sum_hostEdgeWeight]
  have hp : 0 ≤ (Fintype.card A : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
  by_cases hz : (Fintype.card A : ℝ) ^ k = 0
  · simp only [hz, div_zero, zero_le_one]
  · exact (div_le_one (lt_of_le_of_ne hp (Ne.symm hz))).mpr
      (SelectorParameters.factorial_mul_choose_le_pow k (Fintype.card A))

variable {J : Type v} {W : J → Type w} {C : Type z} {k : ℕ}
  [Fintype J] [∀ j, Fintype (W j)] [DecidableEq A]

omit [Fintype J] [∀ j, Fintype (W j)] in
/-- Every actually embedded child assignment has the same original-host mass. -/
theorem hostEdgeWeight_embeddedAssignmentEdge (ι : Sigma W ↪ A)
    (x : Σ e : Face k J, LocalVertices W e.val) :
    hostEdgeWeight k (embeddedAssignmentEdge ι x) =
      (k.factorial : ℝ) / (Fintype.card A : ℝ) ^ k := by
  simp only [hostEdgeWeight, card_embeddedAssignmentEdge, ite_true]

omit [Fintype J] [∀ j, Fintype (W j)] in
/-- Injected assignment sets keep their exact factorial-normalized mass. -/
theorem sum_hostEdgeWeight_image_assignments (ι : Sigma W ↪ A)
    (S : Finset (Σ e : Face k J, LocalVertices W e.val)) :
    (∑ E ∈ S.image (embeddedAssignmentEdge ι), hostEdgeWeight k E) =
      (k.factorial : ℝ) * S.card / (Fintype.card A : ℝ) ^ k := by
  rw [Finset.sum_image (fun _ _ _ _ h => embeddedAssignmentEdge_injective ι h)]
  simp only [hostEdgeWeight_embeddedAssignmentEdge, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The original-domain source edit cost is exactly the retained actual
child error count normalized by the original host order. -/
theorem sum_hostEdgeWeight_changed_liftFaceSource (H : Finset A → C)
    (ι : Sigma W ↪ A) (f : ∀ e : Face k J, LocalVertices W e.val → C) :
    (∑ E ∈ changedLabels H (liftFaceSource H ι f), hostEdgeWeight k E) =
      (k.factorial : ℝ) *
        colourEditCount (hostFaceSource (fun E => H (E.image ι))) f /
          (Fintype.card A : ℝ) ^ k := by
  rw [changedLabels_liftFaceSource_eq_image, sum_hostEdgeWeight_image_assignments]
  congr 2
  exact_mod_cast card_changedLabels_sigma_source
    (hostFaceSource (fun E => H (E.image ι))) f

end SingletonTransfer.Regularity.VertexRefinement
