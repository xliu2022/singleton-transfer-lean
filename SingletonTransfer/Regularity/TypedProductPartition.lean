module

public import SingletonTransfer.Regularity.UnaryProductPartition
public import SingletonTransfer.Regularity.RefinementEnergy

/-!
# Actual coordinate partitions of a typed finite product

Coordinates may have different finite spaces and different probability laws.
Splitting each coordinate by one side of an actual box doubles its labels
and makes that whole box measurable in the refined product partition.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

abbrev TypedProductPartition (J : Type u) (X : J → Type v) :=
  ∀ i, UnaryPartition (X i)

namespace TypedProductPartition

variable {J : Type u} {X : J → Type v}

def profile (P : TypedProductPartition J X) (x : ∀ i, X i) : ∀ i, Fin (P i).size :=
  fun i => (P i).label (x i)

def Refines (Q P : TypedProductPartition J X) : Prop := ∀ i, (Q i).Refines (P i)

theorem Refines.refl (P : TypedProductPartition J X) : P.Refines P :=
  fun i => UnaryPartition.Refines.refl (P i)

theorem Refines.trans {P Q R : TypedProductPartition J X}
    (hRQ : R.Refines Q) (hQP : Q.Refines P) : R.Refines P :=
  fun i => (hRQ i).trans (hQP i)

theorem Refines.profile_factors {P Q : TypedProductPartition J X}
    (hQP : Q.Refines P) : P.profile.FactorsThrough Q.profile := by
  intro x y h
  exact funext fun i => hQP i (congrFun h i)

/-- The indiscrete coordinate partition has one genuine label in every space. -/
def indiscrete : TypedProductPartition J X := fun _ => ⟨1, fun _ => 0⟩

/-- One actual membership bit is retained in each coordinate. -/
def splitBox (P : TypedProductPartition J X) (Z : ∀ i, Finset (X i)) :
    TypedProductPartition J X := fun i =>
  { size := Fintype.card (Fin (P i).size × Bool)
    label := fun x => (Fintype.equivFin _) ((P i).label x, decide (x ∈ Z i)) }

theorem splitBox_size (P : TypedProductPartition J X) (Z : ∀ i, Finset (X i)) (i : J) :
    (P.splitBox Z i).size = (P i).size * 2 := by
  simp only [splitBox, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

theorem splitBox_refines (P : TypedProductPartition J X) (Z : ∀ i, Finset (X i)) :
    (P.splitBox Z).Refines P := by
  intro i x y h
  exact congrArg Prod.fst ((Fintype.equivFin _).injective h)

theorem splitBox_mem (P : TypedProductPartition J X) (Z : ∀ i, Finset (X i))
    (i : J) {x y : X i} (h : (P.splitBox Z i).label x = (P.splitBox Z i).label y) :
    x ∈ Z i ↔ y ∈ Z i := by
  exact decide_eq_decide.mp (congrArg Prod.snd ((Fintype.equivFin _).injective h))

variable [Fintype J] [DecidableEq J]

theorem indicator_box_factors (P : TypedProductPartition J X) (Z : ∀ i, Finset (X i)) :
    (indicator (Fintype.piFinset Z)).FactorsThrough (P.splitBox Z).profile := by
  intro x y h
  have hm : x ∈ Fintype.piFinset Z ↔ y ∈ Fintype.piFinset Z := by
    simp only [Fintype.mem_piFinset]
    exact forall_congr' fun i => P.splitBox_mem Z i (congrFun h i)
  by_cases hx : x ∈ Fintype.piFinset Z
  · simp only [indicator, hx, hm.mp hx, ite_true]
  · have hy := mt hm.mpr hx
    simp only [indicator, hx, hy, ite_false]

variable [∀ i, Fintype (X i)]

def step (P : TypedProductPartition J X) (μ : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) : (∀ i, X i) → ℝ :=
  conditionalAverage (piWeight μ) P.profile f

def energy (P : TypedProductPartition J X) (μ : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) : ℝ :=
  partitionEnergy (piWeight μ) P.profile f

theorem energy_nonneg (P : TypedProductPartition J X) {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, ∀ x, 0 ≤ μ i x) (f : (∀ i, X i) → ℝ) : 0 ≤ P.energy μ f :=
  partitionEnergy_nonneg (fun x => Finset.prod_nonneg fun i _ => hμ i (x i)) _ _

theorem energy_le_one (P : TypedProductPartition J X) {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) {f : (∀ i, X i) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : P.energy μ f ≤ 1 :=
  partitionEnergy_le_one (isProbabilityWeight_pi hμ) hf _

theorem step_mem_Icc (P : TypedProductPartition J X) {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, ∀ x, 0 ≤ μ i x) {f : (∀ i, X i) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : ∀ i, X i) :
    P.step μ f x ∈ Set.Icc (0 : ℝ) 1 :=
  conditionalAverage_mem_Icc
    (fun y => Finset.prod_nonneg fun i _ => hμ i (y i)) hf _ _

theorem splitBox_discrepancy_sq_le_energy (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (Z : ∀ i, Finset (X i)) :
    (inner (piWeight μ) (fun x => f x - P.step μ f x)
      (indicator (Fintype.piFinset Z)))^2 ≤
        (P.splitBox Z).energy μ f - P.energy μ f := by
  have hprob := isProbabilityWeight_pi hμ
  have hsq := test_discrepancy_sq_le_increment hprob.1 P.profile
    (P.splitBox Z).profile f (indicator (Fintype.piFinset Z))
    (P.splitBox_refines Z).profile_factors (P.indicator_box_factors Z)
  rw [normSq_indicator] at hsq
  apply hsq.trans
  apply mul_le_of_le_one_right
  · exact sub_nonneg.mpr (partitionEnergy_mono hprob.1 P.profile
      (P.splitBox Z).profile f (P.splitBox_refines Z).profile_factors)
  · exact mass_le_one hprob _

end TypedProductPartition
end SingletonTransfer.Regularity
