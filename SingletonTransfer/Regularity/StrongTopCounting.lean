module

public import SingletonTransfer.Regularity.AmplifiedCountingTelescope
public import SingletonTransfer.Regularity.CommonFaceTestCounts
public import SingletonTransfer.Regularity.LowerCountBudgets
public import SingletonTransfer.Regularity.LowerOverlapCounting

/-!
# Top counting with a density-independent top tolerance

The top tolerance is fixed before the positive lower densities. Those
densities then determine one lower tolerance and one common test count,
before all actual vertex classes and face relations.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] [Fintype I]

private theorem exists_top_tolerance_of_overlap_counts
    (L T : Finset (Finset I)) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hL : ∀ Y ∈ L, Y.card < k) (hT : ∀ X ∈ T, X.card = k)
    (hfaces : ∀ X ∈ T, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    {dmin : ℝ} (hdmin : 0 < dmin)
    (hlower : ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
      (d : Finset I → ℝ) (η : ℝ),
      (∀ Y ∈ L, d Y ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ η →
      (∀ m : ℕ, m ≤ 2 * L.card →
        (m : ℝ) * η ≤ (1 / 4 : ℝ) * (∏ Y ∈ L, d Y) ^ 2) →
      (∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
        (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y) η) →
      ∀ X ∈ T,
        ((lowerDomain R X).card : ℝ) ≤ (5 / 4 : ℝ) *
          (∏ Y ∈ properFaces X, d Y) * (Fintype.card (LocalVertices V X) : ℝ) ∧
        average (fun b : LocalVertices V (Finset.univ \ X) =>
          average (fun c : LocalVertices V (Finset.univ \ X) =>
            ((fiber (globalDomain R L) X b ∩
              fiber (globalDomain R L) X c).card : ℝ))) ≤
                2 * (∏ Y ∈ L.filter (fun Y => ¬ Y ⊆ X), d Y) ^ 2 *
                  ((lowerDomain R X).card : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ dlow : Finset I → ℝ,
      (∀ Y ∈ L, dlow Y ∈ Set.Ioc (0 : ℝ) 1) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
          (dtop : Finset I → ℝ),
          (∀ X ∈ T, dtop X ∈ Set.Icc dmin 1) →
          (∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
            (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (dlow Y) η) →
          (∀ X ∈ T, RegularOn (R X) (lowerDomain R X)
            (FacePartition.FaceTest Q (⟨X, rfl⟩ : Face X.card I)) (dtop X) δ) →
          (1 / 2 : ℝ) * (∏ X ∈ T, dtop X) * (∏ Y ∈ L, dlow Y) *
              (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card ∧
          (1 / 2 : ℝ) * dmin ^ T.card * (∏ Y ∈ L, dlow Y) *
              (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card ∧
          (globalDomain R (L ∪ T)).Nonempty := by
  obtain ⟨ε, hε, hεbudget⟩ := exists_positive_top_amplification_budget T hdmin
  have hδ : 0 < ε ^ 2 / 4 := by positivity
  refine ⟨ε ^ 2 / 4, hδ, fun dlow hdlow => ?_⟩
  let p : ℝ := ∏ Y ∈ L, dlow Y
  let α (X : Finset I) : ℝ := ∏ Y ∈ properFaces X, dlow Y
  let μ (X : Finset I) : ℝ := ∏ Y ∈ L.filter (fun Y => ¬ Y ⊆ X), dlow Y
  have hp : 0 < p := Finset.prod_pos fun Y hY => (hdlow Y hY).1
  have hd : ∀ Y ∈ L, dlow Y ∈ Set.Icc (0 : ℝ) 1 :=
    fun Y hY => ⟨(hdlow Y hY).1.le, (hdlow Y hY).2⟩
  have hμ : ∀ X, 0 < μ X := by
    intro X
    exact Finset.prod_pos fun Y hY => (hdlow Y (Finset.mem_filter.mp hY).1).1
  obtain ⟨η, hη, hsmall⟩ := exists_uniform_lower_counting_tolerance L.card hp
  obtain ⟨Q, hQ, q, hq⟩ := exists_bounded_union_amplification_counts hε μ hμ
  refine ⟨η, hη, Q, hQ, ?_⟩
  intro V _ _ R dtop hdtop hlowreg htopreg
  have hlocal := hlower V R dlow η hd hη.le hsmall hlowreg
  have hdT : ∀ X ∈ T, dtop X ∈ Set.Icc (0 : ℝ) 1 :=
    fun X hX => ⟨hdmin.le.trans (hdtop X hX).1, (hdtop X hX).2⟩
  have hfactor : ∀ X ∈ T, α X * μ X = p := by
    intro X hX
    have hf := filter_subset_eq_properFaces L X hpos
      (fun Y hY => by rw [hT X hX]; exact hL Y hY) (hfaces X hX)
    dsimp only [α, μ, p]
    rw [← hf]
    exact Finset.prod_filter_mul_prod_filter_not L (fun Y => Y ⊆ X) dlow
  have hα : ∀ X ∈ T, 0 ≤ α X := by
    intro X hX
    apply Finset.prod_nonneg
    intro Y hY
    obtain ⟨hYX, hYpos, hcard⟩ := (mem_properFaces X Y).mp hY
    exact (hd Y (hfaces X hX Y hYX hYpos hcard)).1
  have hvol : ∀ X ∈ T, ((lowerDomain R X).card : ℝ) ≤
      2 * α X * (Fintype.card (LocalVertices V X) : ℝ) := by
    intro X hX
    have hv := (hlocal X hX).1
    have hn := mul_nonneg (hα X hX)
      (Nat.cast_nonneg (Fintype.card (LocalVertices V X)) :
        (0 : ℝ) ≤ Fintype.card (LocalVertices V X))
    change ((lowerDomain R X).card : ℝ) ≤
      (5 / 4 : ℝ) * α X * (Fintype.card (LocalVertices V X) : ℝ) at hv
    nlinarith only [hv, hn]
  have hcount := card_globalDomain_union_approx_top_product_of_overlap R L T
    hk hL hT hfaces q dtop (fun _ => ε ^ 2 / 4) (fun _ => ε) μ hdT
    (fun X _ => (hq X).1)
    (fun X hX =>
      (FacePartition.regularOn_faceTest_of_le (e := (⟨X, rfl⟩ : Face X.card I))
        (htopreg X hX)
        (hq X).1 (hq X).2.1).discrepancyOn (hdT X hX) hδ.le)
    (fun X hX => (hlocal X hX).2) (fun X _ => (hq X).2.2)
  have hscaled := hcount.trans (top_count_error_le_of_volume R T α μ hε.le
    (fun X _ => (hμ X).le) hfactor hvol)
  have hbasebudget : (∑ _Y ∈ L, η) ≤ (1 / 4 : ℝ) * p := by
    have hs := hsmall L.card (by omega)
    have hp2 : p ^ 2 ≤ p :=
      density_product_sq_le_subproduct L L dlow (Finset.Subset.refl L) hd
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      hs.trans (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hbase := (card_globalDomain_relative_bounds R L dlow (fun _ => η) (1 / 4)
    hpos hclosed hd (fun _ _ => hη.le) hlowreg hbasebudget).1
  have hbase' : (3 / 4 : ℝ) * p * (Fintype.card (∀ i, V i) : ℝ) ≤
      (globalDomain R L).card := by
    simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using hbase
  have hhalf := card_globalDomain_union_ge_half_product R L T dtop hp.le
    (fun X hX => (hdT X hX).1) hbase' hscaled
    (hεbudget dtop (fun X hX => (hdtop X hX).1))
  have hprod : dmin ^ T.card ≤ ∏ X ∈ T, dtop X := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun _ _ => hdmin.le) (fun X hX => (hdtop X hX).1)
  have hfloor := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1 / 2)) hp.le)
    (Nat.cast_nonneg (Fintype.card (∀ i, V i)))
  exact ⟨hhalf, hfloor.trans hhalf,
    globalDomain_union_nonempty_of_half_product R L T dtop hp
      (fun X hX => hdmin.trans_le (hdtop X hX).1) hhalf⟩

/-- A density-independent top tolerance for actual partite counting.
After all positive lower densities are given, choose one positive lower
tolerance and one finite test count, before the vertex classes, relations,
and individual top densities. The conclusion includes the full product
bound, its density-floor form, and a satisfying assignment. -/
theorem exists_top_tolerance_for_strong_counting
    (L T : Finset (Finset I)) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hL : ∀ Y ∈ L, Y.card < k) (hT : ∀ X ∈ T, X.card = k)
    (hfaces : ∀ X ∈ T, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ dlow : Finset I → ℝ,
      (∀ Y ∈ L, dlow Y ∈ Set.Ioc (0 : ℝ) 1) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
          (dtop : Finset I → ℝ),
          (∀ X ∈ T, dtop X ∈ Set.Icc dmin 1) →
          (∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
            (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (dlow Y) η) →
          (∀ X ∈ T, RegularOn (R X) (lowerDomain R X)
            (FacePartition.FaceTest Q (⟨X, rfl⟩ : Face X.card I)) (dtop X) δ) →
          (1 / 2 : ℝ) * (∏ X ∈ T, dtop X) * (∏ Y ∈ L, dlow Y) *
              (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card ∧
          (1 / 2 : ℝ) * dmin ^ T.card * (∏ Y ∈ L, dlow Y) *
              (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card ∧
          (globalDomain R (L ∪ T)).Nonempty := by
  apply exists_top_tolerance_of_overlap_counts L T hk hpos hclosed hL hT hfaces hdmin
  intro V _ _ R d η hd hη hsmall hreg X hX
  exact (lower_overlap_bounds_of_uniform_tolerance R L X d η hpos hclosed
    (fun Y hY => by rw [hT X hX]; exact hL Y hY)
    (hfaces X hX) hd hη hsmall hreg).2

end SingletonTransfer.Regularity.PartiteComplex
