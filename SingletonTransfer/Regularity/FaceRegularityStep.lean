module

public import SingletonTransfer.Regularity.FaceRefinementFamily
public import SingletonTransfer.Regularity.CellEnergy
public import SingletonTransfer.Regularity.UniformCells
public import SingletonTransfer.Regularity.PolyadDensity

/-!
# A genuine face-refinement step for relative regularity

For every irregular polyad choose an actual large union of face intersections
on which its density deviates from the cell density. The common face
refinement records all of those witnesses. If the irregular cells carry mass
at least `δ`, this shared-face refinement increases energy by at least `δ⁴`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- A test is a union of `q` intersections of actual codimension-one faces. -/
def FaceTest (q : ℕ) (e : Face k I) (W : Finset (LocalVertices V e.val)) : Prop :=
  ∃ S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val),
    witnessUnion S e = W

variable (P : FacePartition k I V)

@[simp] theorem labelCell_profile (e : Face k I) (p : P.Profile e) :
    labelCell (P.profile e) p = P.cell e p := by
  ext a
  simp only [mem_labelCell, mem_cell]

/-- The energy of an actual host-edge indicator in the polyad partition. -/
def profileEnergy (e : Face k I) (E : Finset (LocalVertices V e.val)) : ℝ :=
  partitionEnergy (uniformWeight (LocalVertices V e.val)) (P.profile e) (indicator E)

/-- The actual profiles failing relative regularity against the face tests. -/
def badProfiles (e : Face k I) (E : Finset (LocalVertices V e.val)) (q : ℕ)
    (δ : ℝ) : Finset (P.Profile e) :=
  Finset.univ.filter fun p => ¬ RegularOn E (P.cell e p) (FaceTest q e)
    (relativeDensity E (P.cell e p)) δ

@[simp] theorem mem_badProfiles (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (q : ℕ) (δ : ℝ) (p : P.Profile e) :
    p ∈ P.badProfiles e E q δ ↔
      ¬ RegularOn E (P.cell e p) (FaceTest q e)
        (relativeDensity E (P.cell e p)) δ := by
  simp only [badProfiles, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The fraction of actual crossing assignments lying in irregular polyads. -/
def badMass (e : Face k I) (E : Finset (LocalVertices V e.val)) (q : ℕ)
    (δ : ℝ) : ℝ :=
  ∑ p ∈ P.badProfiles e E q δ,
    cellMass (uniformWeight (LocalVertices V e.val)) (P.profile e) p

theorem badMass_nonneg (e : Face k I) (E : Finset (LocalVertices V e.val))
    (q : ℕ) (δ : ℝ) : 0 ≤ P.badMass e E q δ := by
  apply Finset.sum_nonneg
  intro p _
  apply cellMass_nonneg
  intro a
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- The weighted irregular mass is exactly the actual bad-clique count
divided by the number of crossing assignments. -/
theorem badMass_eq_irregularMass_div (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (q : ℕ) (δ : ℝ) :
    P.badMass e E q δ =
      P.irregularMass e Finset.univ
        (fun p => RegularOn E (P.cell e p) (FaceTest q e)
          (relativeDensity E (P.cell e p)) δ) /
        Fintype.card (LocalVertices V e.val) := by
  simp only [badMass, badProfiles, cellMass_uniform, labelCell_profile,
    Finset.sum_filter, irregularMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : RegularOn E (P.cell e p) (FaceTest q e)
      (relativeDensity E (P.cell e p)) δ
  · simp [h]
  · simp only [h, not_false_eq_true, ite_true, ite_false]
    rfl

theorem profileEnergy_nonneg (e : Face k I) (E : Finset (LocalVertices V e.val)) :
    0 ≤ P.profileEnergy e E := by
  apply partitionEnergy_nonneg
  intro a
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem profileEnergy_le_one (e : Face k I) [Nonempty (LocalVertices V e.val)]
    (E : Finset (LocalVertices V e.val)) : P.profileEnergy e E ≤ 1 := by
  apply partitionEnergy_le_one isProbabilityWeight_uniformWeight
  intro a
  by_cases ha : a ∈ E <;> simp [indicator, ha]

theorem Refines.profileEnergy_mono {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val)) :
    P.profileEnergy e E ≤ Q.profileEnergy e E := by
  apply partitionEnergy_mono _ (P.profile e) (Q.profile e) (indicator E)
    (hQP.profile_factors e)
  intro a
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- When irregular polyads carry mass at least `δ`, a genuine common face
refinement gains at least `δ⁴` energy and has an explicit label bound. -/
theorem exists_regularity_step (e : Face k I) [Nonempty (LocalVertices V e.val)]
    (E : Finset (LocalVertices V e.val)) (q : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hbad : δ ≤ P.badMass e E q δ) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ P.size X * 2 ^ (Fintype.card (P.Profile e) * q)) ∧
      P.profileEnergy e E + δ ^ 4 ≤ Q.profileEnergy e E := by
  let μ := uniformWeight (LocalVertices V e.val)
  let f := indicator E
  let J := P.badProfiles e E q δ
  have hex (p : P.Profile e) :
      ∃ S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val),
        ∀ hp : p ∈ J,
          δ * cellMass μ (P.profile e) p ≤ mass μ (witnessUnion S e ∩ P.cell e p) ∧
          δ * mass μ (witnessUnion S e ∩ P.cell e p) ≤
            |inner μ (fun a => f a - conditionalAverage μ (P.profile e) f a)
              (indicator (witnessUnion S e ∩ P.cell e p))| := by
    by_cases hp : p ∈ J
    · have hreg := (P.mem_badProfiles e E q δ p).mp hp
      rw [← P.labelCell_profile e p] at hreg
      obtain ⟨W, ⟨S, hS⟩, hW, hsize, hdisc⟩ :=
        exists_uniform_cell_witness (P.profile e) E p (FaceTest q e) hreg
      have hW' : W ⊆ P.cell e p := by simpa only [labelCell_profile] using hW
      have hsame : witnessUnion S e ∩ P.cell e p = W := by
        rw [hS]
        exact Finset.inter_eq_left.mpr hW'
      refine ⟨S, fun _ => ?_⟩
      rw [hsame]
      exact ⟨hsize, hdisc⟩
    · exact ⟨fun _ _ => ∅, fun h => (hp h).elim⟩
  let S := fun p => Classical.choose (hex p)
  have hS (p : P.Profile e) := Classical.choose_spec (hex p)
  let W (p : P.Profile e) := witnessUnion (S p) e ∩ P.cell e p
  let Q := P.refineWitnessFamily S
  have hQP : Q.Refines P := P.refineWitnessFamily_refines S
  refine ⟨Q, hQP, P.refineWitnessFamily_size_le S, ?_⟩
  have hsupport (p : P.Profile e) (a : LocalVertices V e.val) (ha : a ∈ W p) :
      P.profile e a = p :=
    (P.mem_cell e p a).mp (Finset.mem_inter.mp ha).2
  have hmeas (p : P.Profile e) (_hp : p ∈ J) :
      (indicator (W p)).FactorsThrough (Q.profile e) :=
    P.witnessFamily_inter_cell_indicator_factors_profile S p e p
  have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_uniformWeight
  exact cell_witness_energy_increment_of_mass hμ.1 (P.profile e) (Q.profile e) f
    (hQP.profile_factors e) W hsupport J hmeas hδ.le
    (fun p hp => (hS p hp).1) (fun p hp => (hS p hp).2) hbad

end SingletonTransfer.Regularity.FacePartition
