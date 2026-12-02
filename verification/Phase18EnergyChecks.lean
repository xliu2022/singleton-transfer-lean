module

public import SingletonTransfer.Regularity.FamilyEnergyTransfer
public import SingletonTransfer.Regularity.DensityChangeProfiles
public import SingletonTransfer.Regularity.TrivialPartition

/-! Kernel examples for actual energy-gap transfer, including sharp and
zero-mass cases. No evaluator or native decision procedure is used. -/

@[expose] public section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.WeightedKernel

noncomputable section

attribute [local instance] Classical.propDecidable
local instance : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a = b)
local instance : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

private theorem identity_average {X : Type*} [Fintype X]
    (μ f : X → ℝ) (x : X) :
    conditionalAverage μ id f x = μ x * f x / μ x := by
  let : DecidableEq X := fun a b => Classical.propDecidable (a = b)
  simp only [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight,
    id_eq, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_singleton]

private theorem constant_average {X : Type*} [Fintype X]
    (μ f : X → ℝ) (x : X) :
    conditionalAverage μ (fun _ => ()) f x = (∑ y, μ y * f y) / (∑ y, μ y) := by
  simp [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight]

private def balanced : Fin 2 → ℝ := fun _ => 1 / 2
private def coarse : Fin 2 → Unit := fun _ => ()
private def fine : Fin 2 → Fin 2 := id
private def value : Fin 2 → ℝ := fun x => x.val

private theorem coarse_average (μ f : Fin 2 → ℝ) (x : Fin 2) :
    conditionalAverage μ coarse f x = (∑ y, μ y * f y) / (∑ y, μ y) := by
  unfold coarse
  exact constant_average μ f x

-- Splitting one half-dense cell into two singletons gains exactly 1/4 energy.
example : partitionEnergy balanced fine value - partitionEnergy balanced coarse value =
    1 / 4 := by
  simp only [partitionEnergy, normSq, fine, identity_average, coarse_average]
  norm_num [balanced, value, Fin.sum_univ_two]

-- The threshold-1/2 exceptional set has mass one, so the square-mass bound is sharp.
example : mass balanced (largeAverageChange balanced coarse fine value (1 / 2)) = 1 := by
  have h : largeAverageChange balanced coarse fine value (1 / 2) = Finset.univ := by
    ext x
    simp only [mem_largeAverageChange, fine, identity_average, coarse_average,
      Finset.mem_univ, iff_true]
    fin_cases x <;> norm_num [balanced, value, Fin.sum_univ_two]
  rw [h]
  norm_num [mass, balanced]

example : mass balanced (largeAverageChange balanced coarse fine value (1 / 2)) *
      (1 / 2 : ℝ) ^ 2 ≤
    partitionEnergy balanced fine value - partitionEnergy balanced coarse value := by
  exact largeAverageChange_mass_mul_sq_le (by intro x; norm_num [balanced])
    coarse fine value (by intro x y _; rfl) (by norm_num)

-- Cauchy--Schwarz is also sharp in this two-point example.
example : (mean balanced fun x =>
      |conditionalAverage balanced fine value x - conditionalAverage balanced coarse value x|) ^ 2 =
    partitionEnergy balanced fine value - partitionEnergy balanced coarse value := by
  simp only [mean, partitionEnergy, normSq, fine, identity_average, coarse_average]
  norm_num [balanced, value, Fin.sum_univ_two]

private def concentrated : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0

-- A point in a zero-mass fine cell can change average by one without any energy loss.
example : (largeAverageChange concentrated coarse fine (fun _ => 1) 1).card = 1 ∧
    mass concentrated (largeAverageChange concentrated coarse fine (fun _ => 1) 1) = 0 ∧
    partitionEnergy concentrated fine (fun _ => 1) -
      partitionEnergy concentrated coarse (fun _ => 1) = 0 := by
  simp only [mass, largeAverageChange, partitionEnergy, normSq, fine, identity_average, coarse_average]
  norm_num [concentrated, Finset.sum_filter, Fin.sum_univ_two, Finset.univ_fin2,
    Finset.filter_insert, Finset.filter_singleton]

-- The nondivided form genuinely includes zero threshold and an empty ambient type.
example : mass (fun _ : Fin 0 => (0 : ℝ))
      (largeAverageChange (fun _ : Fin 0 => (0 : ℝ)) (fun _ => ())
        (fun x => x) (fun _ => (7 : ℝ)) 0) * (0 : ℝ) ^ 2 ≤
    partitionEnergy (fun _ : Fin 0 => (0 : ℝ)) (fun x => x) (fun _ => (7 : ℝ)) -
      partitionEnergy (fun _ : Fin 0 => (0 : ℝ)) (fun _ => ()) (fun _ => (7 : ℝ)) := by
  exact largeAverageChange_mass_mul_sq_le (by intro x; exact le_rfl)
    (fun _ => ()) (fun x => x) (fun _ => 7) (by intro x y _; rfl) le_rfl

-- The density-transfer conclusion keeps every original dense point at threshold zero.
example : mass balanced (Finset.univ.filter fun x =>
      (1 / 2 : ℝ) ≤ conditionalAverage balanced coarse value x) ≤
    mass balanced (Finset.univ.filter fun x =>
      (1 / 2 : ℝ) - 1 / 2 ≤ conditionalAverage balanced fine value x) +
        (partitionEnergy balanced fine value - partitionEnergy balanced coarse value) /
          (1 / 2 : ℝ) ^ 2 := by
  exact dense_mass_le_fine_dense_mass_add_gap (by intro x; norm_num [balanced])
    coarse fine value (by intro x y _; rfl) (1 / 2) (by norm_num)

private def pairFace : Face 2 (Fin 2) := ⟨Finset.univ, by decide⟩
private abbrev Classes (_ : Fin 2) := Fin 2
private def singleCell := FacePartition.trivial 2 (Fin 2) Classes

-- A positive threshold marks no actual fine profile when the partition is unchanged.
example : FacePartition.densityChangeProfiles singleCell singleCell pairFace Finset.univ
      (1 / 3) = ∅ := by
  have h : FacePartition.densityChangeSet singleCell singleCell pairFace Finset.univ
      (1 / 3) = ∅ := by
    ext a
    simp only [FacePartition.mem_densityChangeSet, sub_self, abs_zero]
    norm_num
  simp only [FacePartition.densityChangeProfiles, h, Finset.image_empty]

-- At zero threshold the exact union-of-fibers identity counts all four assignments.
example : (∑ p ∈ FacePartition.densityChangeProfiles singleCell singleCell pairFace
      Finset.univ 0, (singleCell.cell pairFace p).card) = 4 := by
  rw [(FacePartition.Refines.refl singleCell).sum_card_densityChangeProfiles]
  have h : FacePartition.densityChangeSet singleCell singleCell pairFace Finset.univ 0 =
      Finset.univ := by
    ext a
    simp only [FacePartition.mem_densityChangeSet, sub_self, abs_zero, le_refl,
      Finset.mem_univ]
  rw [h, Finset.card_univ]
  change Fintype.card (pairFace.val → Fin 2) = 4
  simp [pairFace]

-- Two colours are charged to one common energy gap, including an empty edge colour.
example : (∑ j : Fin 2, ∑ e : Face 2 (Fin 2),
      ((FacePartition.densityChangeSet singleCell singleCell e
        (if j = 0 then Finset.univ else ∅) (1 / 2)).card : ℝ) /
        Fintype.card (LocalVertices Classes e.val)) ≤ 0 := by
  apply (FacePartition.Refines.refl singleCell).sum_family_densityChange_fraction_le_of_gap
    (E := fun j _ => if j = 0 then Finset.univ else ∅) (η := 1 / 2)
  · norm_num
  · simp
