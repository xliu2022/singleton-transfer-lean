module

public import SingletonTransfer.Regularity.LowerCountBudgets
public import SingletonTransfer.Regularity.OverlapFromCounts
public import SingletonTransfer.Regularity.DoubledDomains
public import SingletonTransfer.Regularity.DoubledProducts
public import SingletonTransfer.Regularity.TypeMapRegularity

/-!
# The overlap hypothesis follows from actual lower regularity

Count the lower complex twice with the selected face shared. Local
injectivity of its type map preserves every lower regularity condition.
The exact doubled count and the local lower-domain count then give the
second-moment estimate required by top-layer union amplification.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

omit [Fintype I] [∀ i, Nonempty (V i)] in
/-- Every copied lower face inherits the original regularity parameters. -/
theorem regularOn_doubledFaces
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L : Finset (Finset I)) (X : Finset I) (d : Finset I → ℝ) (η : ℝ)
    (hpos : ∀ Y ∈ L, 0 < Y.card)
    (hreg : ∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y) η) :
    ∀ Z ∈ doubledFaces X L,
      RegularOn (pullbackRelations (doubledType X) R Z)
        (lowerDomain (pullbackRelations (doubledType X) R) Z)
        (FacePartition.FaceTest 1 (⟨Z, rfl⟩ : Face Z.card (DoubleIndex X)))
        (d (Z.image (doubledType X))) η := by
  intro Z hZ
  exact regularOn_pullbackRelations (doubledType X) R Z
    (doubledFaces_locally_injective X L hZ) (doubledFaces_card_pos X L hpos hZ)
    (hreg _ (doubledFaces_image_mem X L hZ))

omit [∀ i, Nonempty (V i)] in
/-- Relative upper counting on the actual doubled lower complex. -/
theorem doubled_count_le_of_regular
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L : Finset (Finset I)) (X : Finset I) (d : Finset I → ℝ) (η : ℝ)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hd : ∀ Y ∈ L, d Y ∈ Set.Icc (0 : ℝ) 1) (hη : 0 ≤ η)
    (hreg : ∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y) η)
    (hbudget : ((doubledFaces X L).card : ℝ) * η ≤ (1 / 4 : ℝ) *
      (∏ Z ∈ doubledFaces X L, d (Z.image (doubledType X)))) :
    ((globalDomain (pullbackRelations (doubledType X) R)
      (doubledFaces X L)).card : ℝ) ≤ (5 / 4 : ℝ) *
      (∏ Z ∈ doubledFaces X L, d (Z.image (doubledType X))) *
        (Fintype.card (∀ j : DoubleIndex X, V (doubledType X j)) : ℝ) := by
  have hregD := regularOn_doubledFaces R L X d η hpos hreg
  have hu := (card_globalDomain_relative_bounds
    (pullbackRelations (doubledType X) R) (doubledFaces X L)
    (fun Z => d (Z.image (doubledType X))) (fun _ => η) (1 / 4 : ℝ)
    (fun Z hZ => doubledFaces_card_pos X L hpos hZ) (hclosed.doubledFaces X)
    (fun Z hZ => hd _ (doubledFaces_image_mem X L hZ))
    (fun _ _ => hη) hregD (by simpa only [Finset.sum_const, nsmul_eq_mul] using hbudget)).2
  simpa only [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] using hu

omit [∀ i, Nonempty (V i)] in
/-- A regular doubled lower complex bounds the full sum of actual pair
intersections, with shared densities counted once and all others twice. -/
theorem doubled_fiber_sum_le_of_regular
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L : Finset (Finset I)) (X : Finset I) (d : Finset I → ℝ) (η : ℝ)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hd : ∀ Y ∈ L, d Y ∈ Set.Icc (0 : ℝ) 1) (hη : 0 ≤ η)
    (hreg : ∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y) η)
    (hbudget : ((doubledFaces X L).card : ℝ) * η ≤ (1 / 4 : ℝ) *
      (∏ Z ∈ doubledFaces X L, d (Z.image (doubledType X)))) :
    (∑ b : LocalVertices V (Finset.univ \ X),
      ∑ c : LocalVertices V (Finset.univ \ X),
        ((fiber (globalDomain R L) X b ∩ fiber (globalDomain R L) X c).card : ℝ)) ≤
      (5 / 4 : ℝ) * (∏ Y ∈ L.filter (fun Y => Y ⊆ X), d Y) *
        (∏ Y ∈ L.filter (fun Y => ¬ Y ⊆ X), d Y) ^ 2 *
          (Fintype.card (LocalVertices V X) : ℝ) *
            (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ) ^ 2 := by
  have hu := doubled_count_le_of_regular R L X d η hpos hclosed hd hη hreg hbudget
  have hcast : ((globalDomain (pullbackRelations (doubledType X) R)
      (doubledFaces X L)).card : ℝ) =
      ∑ b : LocalVertices V (Finset.univ \ X),
        ∑ c : LocalVertices V (Finset.univ \ X),
          ((fiber (globalDomain R L) X b ∩ fiber (globalDomain R L) X c).card : ℝ) := by
    exact cast_card_globalDomain_doubled R L X
  rw [hcast, prod_doubledFaces X L d,
    card_doubled_assignments (V := V) X, Nat.cast_mul, Nat.cast_pow] at hu
  simpa only [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num, mul_assoc] using hu

/-- A single lower tolerance, chosen using only the lower densities and
pattern size, supplies local volumes and the actual overlap moment. -/
theorem lower_overlap_bounds_of_uniform_tolerance
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L : Finset (Finset I)) (X : Finset I) (d : Finset I → ℝ) (η : ℝ)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hrank : ∀ Y ∈ L, Y.card < X.card)
    (hfaces : ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    (hd : ∀ Y ∈ L, d Y ∈ Set.Icc (0 : ℝ) 1) (hη : 0 ≤ η)
    (hsmall : ∀ m : ℕ, m ≤ 2 * L.card →
      (m : ℝ) * η ≤ (1 / 4 : ℝ) * (∏ Y ∈ L, d Y) ^ 2)
    (hreg : ∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y) η) :
    (3 / 4 : ℝ) * (∏ Y ∈ properFaces X, d Y) *
        (Fintype.card (LocalVertices V X) : ℝ) ≤ (lowerDomain R X).card ∧
    ((lowerDomain R X).card : ℝ) ≤ (5 / 4 : ℝ) *
        (∏ Y ∈ properFaces X, d Y) * (Fintype.card (LocalVertices V X) : ℝ) ∧
    average (fun b : LocalVertices V (Finset.univ \ X) =>
      average (fun c : LocalVertices V (Finset.univ \ X) =>
        ((fiber (globalDomain R L) X b ∩ fiber (globalDomain R L) X c).card : ℝ))) ≤
      2 * (∏ Y ∈ L.filter (fun Y => ¬ Y ⊆ X), d Y) ^ 2 *
        ((lowerDomain R X).card : ℝ) := by
  have hsub : properFaces X ⊆ L := properFaces_subset_of_lower_conditions hfaces
  have hproper : (properFaces X).card ≤ 2 * L.card := by
    have h := Finset.card_le_card hsub
    omega
  have hsqLocal := density_product_sq_le_subproduct L (properFaces X) d hsub hd
  have hlocalBudget : (∑ Y ∈ properFaces X, η) ≤
      (1 / 4 : ℝ) * (∏ Y ∈ properFaces X, d Y) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (hsmall _ hproper).trans (mul_le_mul_of_nonneg_left hsqLocal (by norm_num))
  have hlocal := lowerDomain_relative_bounds R X d (fun _ => η) (1 / 4 : ℝ)
    (fun Y hY => hd Y (hsub hY)) (fun _ _ => hη)
    (fun Y hY => hreg Y (hsub hY)) hlocalBudget
  norm_num only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at hlocal
  have hα : (∏ Y ∈ L.filter (fun Y => Y ⊆ X), d Y) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg (fun Y hY => (hd Y (Finset.mem_filter.mp hY).1).1),
      Finset.prod_le_one₀ (fun Y hY => (hd Y (Finset.mem_filter.mp hY).1).1)
        (fun Y hY => (hd Y (Finset.mem_filter.mp hY).1).2)⟩
  have hsqDouble : (∏ Y ∈ L, d Y) ^ 2 ≤
      ∏ Z ∈ doubledFaces X L, d (Z.image (doubledType X)) := by
    rw [prod_doubledFaces,
      ← Finset.prod_filter_mul_prod_filter_not L (fun Y => Y ⊆ X) d]
    exact density_product_sq_le_doubled_product hα
  have hdoubleBudget : ((doubledFaces X L).card : ℝ) * η ≤
      (1 / 4 : ℝ) * (∏ Z ∈ doubledFaces X L, d (Z.image (doubledType X))) :=
    (hsmall _ (card_doubledFaces_le X L)).trans
      (mul_le_mul_of_nonneg_left hsqDouble (by norm_num))
  have hu := doubled_fiber_sum_le_of_regular R L X d η hpos hclosed hd hη hreg hdoubleBudget
  rw [filter_subset_eq_properFaces L X hpos hrank hfaces] at hu
  exact ⟨hlocal.1, hlocal.2,
    average_pair_intersection_le_two_of_counts
      (fiber (globalDomain R L) X) (lowerDomain R X) hlocal.1 hu⟩

end SingletonTransfer.Regularity.PartiteComplex
