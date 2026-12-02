module

public import SingletonTransfer.Regularity.RestrictedDecodedEnergy
public import SingletonTransfer.Regularity.ChangedSourceFamilyEnergy

/-!
# Actual face-family energy on a coherent hierarchy

One hierarchy supplies every constituent's restricted profile. Its source
colouring is allowed to vary independently on each constituent. A single
compatible hierarchy decoder and actual source edits give a quantified
energy comparison between hierarchies with different alphabets.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s k c : ℕ} {a b : ℕ → ℕ}

/-- Sum actual local profile energies over every colour and constituent. -/
def hierarchyColourEnergy (P : Labeling V s a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) : ℝ :=
  ∑ j : Fin c, ∑ e : Face k I,
    partitionEnergy (uniformWeight (LocalVertices V e.val))
      (ofAssignment (P.restrict e.val)) (indicator (labelCell (f e) j))

/-- Source edits are charged by actual constituent assignment fractions,
without a multiplier for the number of available colours. -/
theorem abs_hierarchyColourEnergy_source_sub_le (P : Labeling V s a)
    (f g : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    |hierarchyColourEnergy P f - hierarchyColourEnergy P g| ≤
      4 * FacePartition.colourEditMass f g := by
  unfold hierarchyColourEnergy
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e, |∑ j : Fin c,
        (partitionEnergy (uniformWeight (LocalVertices V e.val))
          (ofAssignment (P.restrict e.val)) (indicator (labelCell (f e) j)) -
        partitionEnergy (uniformWeight (LocalVertices V e.val))
          (ofAssignment (P.restrict e.val)) (indicator (labelCell (g e) j)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, 4 * (((changedLabels (f e) (g e)).card : ℝ) /
        Fintype.card (LocalVertices V e.val)) :=
      Finset.sum_le_sum (fun e _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (sum_abs_partitionEnergy_colour_sub_le (ofAssignment (P.restrict e.val)) (f e) (g e)))
    _ = _ := by rw [← Finset.mul_sum]; rfl

variable [∀ i, Nonempty (V i)]

theorem hierarchyColourEnergy_nonneg (P : Labeling V s a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    0 ≤ hierarchyColourEnergy P f :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    partitionEnergy_nonneg isProbabilityWeight_uniformWeight.1 _ _))

/-- The capacity bound depends only on the colour count and the fixed index
faces, not the changing hierarchy alphabet. -/
theorem hierarchyColourEnergy_le_card (P : Labeling V s a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    hierarchyColourEnergy P f ≤ (c : ℝ) * Fintype.card (Face k I) := by
  calc
    _ ≤ ∑ _j : Fin c, ∑ _e : Face k I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro e _
      apply partitionEnergy_le_one isProbabilityWeight_uniformWeight
      intro x
      unfold indicator
      split_ifs <;> norm_num
    _ = _ := by simp

/-- Exact refinement increases the energy of the same actual colour family. -/
theorem hierarchyColourEnergy_mono {P : Labeling V s a} {Q : Labeling V s b}
    (hQP : Q.Refines P)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    hierarchyColourEnergy P f ≤ hierarchyColourEnergy Q f := by
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro e _
  exact partitionEnergy_mono isProbabilityWeight_uniformWeight.1 _ _ _
    ((hQP.restrict e.val).profile_factors)

/-- A single compatible decoder pays for all constituent profile energies;
actual source edits pay a separate colour-count-free charge. The common
decoder charge conservatively sums all selected ambient faces. -/
theorem hierarchyColourEnergy_decoded_source_edit_le
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ Y : ↥(completeFaces (I := I) s),
      Profile Y.val s b → Fin (a Y.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    (f g : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    hierarchyColourEnergy P f ≤ hierarchyColourEnergy Q g +
      2 * c * Fintype.card (Face k I) * (∑ Y, η Y) +
        4 * FacePartition.colourEditMass f g := by
  have hd : hierarchyColourEnergy P f ≤ hierarchyColourEnergy Q f +
      2 * c * Fintype.card (Face k I) * (∑ Y, η Y) := by
    calc
      _ ≤ ∑ j : Fin c, ∑ e : Face k I,
          (partitionEnergy (uniformWeight (LocalVertices V e.val))
            (ofAssignment (Q.restrict e.val)) (indicator (labelCell (f e) j)) +
              2 * ∑ Y, η Y) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro e _
        apply partitionEnergy_restrict_decoded_hierarchy_le P Q decode η herror e.val
        intro x
        unfold indicator
        split_ifs <;> norm_num
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hierarchyColourEnergy]
        ring
  have hs := (abs_le.mp (abs_hierarchyColourEnergy_source_sub_le Q f g)).2
  linarith only [hd, hs]

end SingletonTransfer.Regularity.ComplexPartition
