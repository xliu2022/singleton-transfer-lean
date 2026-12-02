module

public import SingletonTransfer.Regularity.FaceEnergyTransfer

/-!
# Energy budgets for changing prescribed colour densities

Refinement energy controls the sum, over actual points, of the absolute
changes in conditional colour densities.  These are the weighted density
costs used when rebalancing each fine cell towards its coarse cell's colour
distribution.  The bounds below retain the actual size of each constituent;
they do not require a lower bound on individual fine-cell sizes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w z

attribute [local instance] Classical.propDecidable

section LabelPartitions

variable {X : Type u} {A : Type v} {B : Type w} {J : Type z}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Fintype B]

/-- A constituent-normalised energy gap bounds the unnormalised sum of
the actual coarse/fine density changes of one relation. -/
theorem sum_abs_cell_density_change_le_of_gap
    (p : X → A) (q : X → B) (E : Finset X) (hpq : p.FactorsThrough q)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : partitionEnergy (uniformWeight X) q (indicator E) -
      partitionEnergy (uniformWeight X) p (indicator E) ≤ ε ^ 2) :
    (∑ x, |relativeDensity E (labelCell q (q x)) -
      relativeDensity E (labelCell p (p x))|) ≤ ε * Fintype.card X := by
  have h := mean_abs_average_change_le_of_gap isProbabilityWeight_uniformWeight
    p q (indicator E) hpq hε hgap
  rw [← average_eq_mean] at h
  simp only [average, conditionalAverage, cellAverage_uniform_indicator] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp h

variable [Fintype J]

/-- Sum the actual density costs over an arbitrary finite family.  The
bound charges each member its own energy tolerance and has no factor for
the number of coarse or fine cells. -/
theorem sum_abs_cell_density_change_le_of_gaps
    (p : X → A) (q : X → B) (E : J → Finset X) (hpq : p.FactorsThrough q)
    (ε : J → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j, partitionEnergy (uniformWeight X) q (indicator (E j)) -
      partitionEnergy (uniformWeight X) p (indicator (E j)) ≤ (ε j) ^ 2) :
    (∑ x, ∑ j, |relativeDensity (E j) (labelCell q (q x)) -
      relativeDensity (E j) (labelCell p (p x))|) ≤
      (∑ j, ε j) * Fintype.card X := by
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    sum_abs_cell_density_change_le_of_gap p q (E j) hpq (hε j) (hgap j)

omit [Fintype J] in
/-- The source relations can be the actual, disjoint colour cells of one
label function.  This is the density term in the total rebalancing cost. -/
theorem sum_colour_density_change_le_of_gaps {c : ℕ}
    (p : X → A) (q : X → B) (f : X → Fin c) (hpq : p.FactorsThrough q)
    (ε : Fin c → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j, partitionEnergy (uniformWeight X) q (indicator (labelCell f j)) -
      partitionEnergy (uniformWeight X) p (indicator (labelCell f j)) ≤ (ε j) ^ 2) :
    (∑ x, ∑ j, |relativeDensity (labelCell f j) (labelCell q (q x)) -
      relativeDensity (labelCell f j) (labelCell p (p x))|) ≤
      (∑ j, ε j) * Fintype.card X :=
  sum_abs_cell_density_change_le_of_gaps p q (fun j => labelCell f j) hpq ε hε hgap

end LabelPartitions

namespace FacePartition

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {J : Type w} [Fintype J]

/-- Actual polyad colour-density changes on one constituent are paid for
by its own profile-energy gaps and its actual number of assignments. -/
theorem Refines.sum_abs_density_change_le_of_gaps {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I)
    (E : J → Finset (LocalVertices V e.val)) (ε : J → ℝ)
    (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j, Q.profileEnergy e (E j) - P.profileEnergy e (E j) ≤ (ε j) ^ 2) :
    (∑ x : LocalVertices V e.val, ∑ j,
      |relativeDensity (E j) (Q.cell e (Q.profile e x)) -
        relativeDensity (E j) (P.cell e (P.profile e x))|) ≤
      (∑ j, ε j) * Fintype.card (LocalVertices V e.val) := by
  have h := sum_abs_cell_density_change_le_of_gaps
    (P.profile e) (Q.profile e) E (hQP.profile_factors e) ε hε hgap
  simpa only [labelCell_profile] using h

/-- The same actual polyad estimate as a fraction of the constituent
assignment space, rather than of any ambient union of constituents. -/
theorem Refines.sum_abs_density_change_fraction_le_of_gaps
    {P Q : FacePartition k I V} (hQP : Q.Refines P) (e : Face k I)
    (E : J → Finset (LocalVertices V e.val)) (ε : J → ℝ)
    (hε : ∀ j, 0 ≤ ε j)
    (hgap : ∀ j, Q.profileEnergy e (E j) - P.profileEnergy e (E j) ≤ (ε j) ^ 2) :
    (∑ x : LocalVertices V e.val, ∑ j,
      |relativeDensity (E j) (Q.cell e (Q.profile e x)) -
        relativeDensity (E j) (P.cell e (P.profile e x))|) /
        Fintype.card (LocalVertices V e.val) ≤ ∑ j, ε j := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  exact hQP.sum_abs_density_change_le_of_gaps e E ε hε hgap

variable [Fintype I]

/-- Summing over colours and constituents retains every constituent's
own normalisation.  No equality of cluster sizes is assumed. -/
theorem Refines.sum_family_abs_density_change_fraction_le_of_gaps
    {P Q : FacePartition k I V} (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (ε : J → Face k I → ℝ) (hε : ∀ j e, 0 ≤ ε j e)
    (hgap : ∀ j e,
      Q.profileEnergy e (E j e) - P.profileEnergy e (E j e) ≤ (ε j e) ^ 2) :
    (∑ e : Face k I,
      (∑ x : LocalVertices V e.val, ∑ j,
        |relativeDensity (E j e) (Q.cell e (Q.profile e x)) -
          relativeDensity (E j e) (P.cell e (P.profile e x))|) /
        Fintype.card (LocalVertices V e.val)) ≤ ∑ j, ∑ e : Face k I, ε j e := by
  calc
    _ ≤ ∑ e : Face k I, ∑ j, ε j e := Finset.sum_le_sum fun e _ =>
      hQP.sum_abs_density_change_fraction_le_of_gaps e (fun j => E j e)
        (fun j => ε j e) (fun j => hε j e) (fun j => hgap j e)
    _ = _ := Finset.sum_comm

end FacePartition

end SingletonTransfer.Regularity
