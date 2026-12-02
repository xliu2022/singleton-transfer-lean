module

public import SingletonTransfer.Regularity.RationalCountingBudgets
public import SingletonTransfer.Regularity.StrongTopCounting

/-! Actual strong counting with executable rational parameter schedules. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] [Fintype I]

/-- Every parameter is the explicit rational formula displayed in the
statement; the conclusion concerns the actual satisfying assignments. -/
theorem rational_strong_counting
    (L T : Finset (Finset I)) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hL : ∀ Y ∈ L, Y.card < k) (hT : ∀ X ∈ T, X.card = k)
    (hfaces : ∀ X ∈ T, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    {τ : ℚ} (hτ : 0 < τ) (dlow : Finset I → ℚ)
    (hdlow : ∀ Y ∈ L, dlow Y ∈ Set.Ioc (0 : ℚ) 1)
    (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (dtop : Finset I → ℝ)
    (hdtop : ∀ X ∈ T, dtop X ∈ Set.Icc (τ : ℝ) 1)
    (hlowreg : ∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (dlow Y : ℝ)
      (rationalLowerTolerance L.card (∏ Y ∈ L, dlow Y) : ℝ))
    (htopreg : ∀ X ∈ T, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest (rationalCommonTestCount L T.card τ dlow)
        (⟨X, rfl⟩ : Face X.card I)) (dtop X)
      (rationalTopTolerance T.card τ : ℝ)) :
    (1 / 2 : ℝ) * (∏ X ∈ T, dtop X) * (∏ Y ∈ L, (dlow Y : ℝ)) *
        (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card ∧
      (1 / 2 : ℝ) * (τ : ℝ)^T.card * (∏ Y ∈ L, (dlow Y : ℝ)) *
        (Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R (L ∪ T)).card := by
  let ε : ℝ := rationalTopAmplitude T.card τ
  let η : ℝ := rationalLowerTolerance L.card (∏ Y ∈ L, dlow Y)
  let p : ℝ := ∏ Y ∈ L, (dlow Y : ℝ)
  let α (X : Finset I) : ℝ := ∏ Y ∈ properFaces X, (dlow Y : ℝ)
  let μ (X : Finset I) : ℝ := ∏ Y ∈ L.filter (fun Y => ¬ Y ⊆ X), (dlow Y : ℝ)
  let q (X : Finset I) := rationalAmplificationCount (rationalTopAmplitude T.card τ)
    (rationalOutsideProduct L dlow X)
  have hε : 0 < ε := Rat.cast_pos.mpr (rationalTopAmplitude_pos T.card hτ)
  have hτR : (0 : ℝ) < τ := Rat.cast_pos.mpr hτ
  have hpQ : (0 : ℚ) < ∏ Y ∈ L, dlow Y :=
    Finset.prod_pos fun Y hY => (hdlow Y hY).1
  have hp : 0 < p := Finset.prod_pos fun Y hY => Rat.cast_pos.mpr (hdlow Y hY).1
  have hη : 0 < η := Rat.cast_pos.mpr (rationalLowerTolerance_pos L.card hpQ)
  have hsmall (m : ℕ) (hm : m ≤ 2*L.card) : (m : ℝ)*η ≤ (1/4 : ℝ)*p^2 := by
    simpa only [η, p, Rat.cast_prod] using rationalLowerTolerance_budget L.card hpQ m hm
  have hd : ∀ Y ∈ L, (dlow Y : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    fun Y hY => ⟨(Rat.cast_pos.mpr (hdlow Y hY).1).le, by exact_mod_cast (hdlow Y hY).2⟩
  have hμ (X : Finset I) : 0 < μ X :=
    Finset.prod_pos fun Y hY => Rat.cast_pos.mpr (hdlow Y (Finset.mem_filter.mp hY).1).1
  have hq (X : Finset I) : 0 < q X ∧ q X ≤ rationalCommonTestCount L T.card τ dlow ∧
      (ε^2/4)/(q X : ℝ) + ((q X : ℝ)-1)*(μ X)^2 ≤ ε*μ X := by
    refine ⟨rationalAmplificationCount_pos _ _, rationalAmplificationCount_le_common L T.card τ dlow X, ?_⟩
    have hb := rationalAmplificationCount_budget (rationalTopAmplitude_pos T.card hτ)
      (rationalOutsideProduct_pos L dlow (fun Y hY => (hdlow Y hY).1) X)
    simpa only [q, ε, μ, rationalOutsideProduct, Rat.cast_prod] using hb
  have hlocal (X : Finset I) (hX : X ∈ T) :=
    (lower_overlap_bounds_of_uniform_tolerance R L X (fun Y => (dlow Y : ℝ)) η hpos hclosed
      (fun Y hY => by rw [hT X hX]; exact hL Y hY)
      (hfaces X hX) hd hη.le hsmall hlowreg).2
  have hdT : ∀ X ∈ T, dtop X ∈ Set.Icc (0 : ℝ) 1 :=
    fun X hX => ⟨hτR.le.trans (hdtop X hX).1, (hdtop X hX).2⟩
  have hfactor : ∀ X ∈ T, α X * μ X = p := by
    intro X hX
    have hf := filter_subset_eq_properFaces L X hpos
      (fun Y hY => by rw [hT X hX]; exact hL Y hY) (hfaces X hX)
    dsimp only [α, μ, p]
    rw [← hf]
    exact Finset.prod_filter_mul_prod_filter_not L (fun Y => Y ⊆ X) (fun Y => (dlow Y : ℝ))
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
    have hn := mul_nonneg (hα X hX) (Nat.cast_nonneg (Fintype.card (LocalVertices V X)))
    change ((lowerDomain R X).card : ℝ) ≤
      (5/4 : ℝ)*α X*(Fintype.card (LocalVertices V X) : ℝ) at hv
    nlinarith only [hv, hn]
  have htopreg' : ∀ X ∈ T, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest (rationalCommonTestCount L T.card τ dlow)
        (⟨X, rfl⟩ : Face X.card I)) (dtop X) (ε^2/4) := by
    intro X hX
    simpa only [rationalTopTolerance, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, ε]
      using htopreg X hX
  have hδ : 0 < ε^2/4 := by positivity
  have hcount := card_globalDomain_union_approx_top_product_of_overlap R L T
    hk hL hT hfaces q dtop (fun _ => ε^2/4) (fun _ => ε) μ hdT
    (fun X _ => (hq X).1)
    (fun X hX =>
      (FacePartition.regularOn_faceTest_of_le (e := (⟨X, rfl⟩ : Face X.card I))
        (htopreg' X hX) (hq X).1 (hq X).2.1).discrepancyOn (hdT X hX) hδ.le)
    (fun X hX => (hlocal X hX).2) (fun X _ => (hq X).2.2)
  have hscaled := hcount.trans (top_count_error_le_of_volume R T α μ hε.le
    (fun X _ => (hμ X).le) hfactor hvol)
  have hbasebudget : (∑ _Y ∈ L, η) ≤ (1/4 : ℝ)*p := by
    have hs := hsmall L.card (by omega)
    have hp2 : p^2 ≤ p := density_product_sq_le_subproduct L L
      (fun Y => (dlow Y : ℝ)) (Finset.Subset.refl L) hd
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      hs.trans (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 1/4))
  have hbase := (card_globalDomain_relative_bounds R L (fun Y => (dlow Y : ℝ))
    (fun _ => η) (1/4) hpos hclosed hd (fun _ _ => hη.le) hlowreg hbasebudget).1
  have hbase' : (3/4 : ℝ)*p*(Fintype.card (∀ i, V i) : ℝ) ≤ (globalDomain R L).card := by
    simpa only [show (1 : ℝ)-1/4 = 3/4 by norm_num] using hbase
  have hhalf := card_globalDomain_union_ge_half_product R L T dtop hp.le
    (fun X hX => (hdT X hX).1) hbase' hscaled
    (rationalTopAmplitude_budget T hτ dtop (fun X hX => (hdtop X hX).1))
  have hprod : (τ : ℝ)^T.card ≤ ∏ X ∈ T, dtop X := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun _ _ => hτR.le) (fun X hX => (hdtop X hX).1)
  have hfloor := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1/2)) hp.le)
    (Nat.cast_nonneg (Fintype.card (∀ i, V i)))
  exact ⟨hhalf, hfloor.trans hhalf⟩

end SingletonTransfer.Regularity.PartiteComplex
