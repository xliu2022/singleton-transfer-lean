module

public import SingletonTransfer.Regularity.CardinalUniformFamilyRefinement
public import SingletonTransfer.Regularity.CardinalUniformEnergyCostRebalance
public import SingletonTransfer.Regularity.HierarchyFaceEncodingExact
public import SingletonTransfer.Regularity.RankThreeEncodedBoundary
public import SingletonTransfer.Regularity.HostColourRepair
public import SingletonTransfer.Regularity.FamilyAverageEditBudget
public import SingletonTransfer.Regularity.ScheduledFaceRebalance

/-!
# An actual rank-three source repair or an actual energy increment

Starting with the actual balanced pair hierarchy and an arbitrary original
triple source, construct a numerical bounded common face refinement and an
actual recolouring regular on every unchanged pair boundary. Its edit cost
is charged to the individual energy increments of that same refinement.
The resulting alternative uses average family energy, so its successful
branch pays a total edit budget without a constituent-count loss.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

private theorem sum_profileEnergy_gap_eq_family
    {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] {c : ℕ} (P Q : FacePartition k I V)
    (E : Fin c → ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    (∑ e, ∑ j, (Q.profileEnergy e (E j e) - P.profileEnergy e (E j e))) =
      Q.familyEnergy E - P.familyEnergy E := by
  rw [Finset.sum_comm]
  simp only [profileEnergy, familyEnergy, totalEnergy, Finset.sum_sub_distrib]

private theorem sum_profileEnergy_gap_eq_hierarchy
    {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {a : ℕ → ℕ} {c : ℕ}
    (P : Labeling V (k - 1) a) (A : FacePartition k I V) (hk : 0 < k)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    (∑ e, ∑ j, (A.profileEnergy e (labelCell (f e) j) -
      P.asFacePartition.profileEnergy e (labelCell (f e) j))) =
        A.familyEnergy (fun j e => labelCell (f e) j) - hierarchyColourEnergy P f := by
  rw [sum_profileEnergy_gap_eq_family P.asFacePartition A (fun j e => labelCell (f e) j),
    familyEnergy_asFacePartition P hk f]

/-- Actual regularization and recolouring, retaining the individual energy
costs before any energy dichotomy is made. All cutoffs precede the actual
index type, vertex classes, balanced pair hierarchy, and original source. -/
theorem exists_rankThree_source_with_energy_cost
    (c : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    {σ γ ν : ℝ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ δraw : ℝ, 0 < δraw ∧ ∀ q t : ℕ, 0 < q →
      ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ P : Labeling V 2 a, BalancedProfiles P σ →
                ∀ f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c,
                  ∃ (A : FacePartition 3 I V)
                    (g : ∀ e : Face 3 I, LocalVertices V e.val → Fin c),
                    A.Refines (P.asFacePartition (k := 3)) ∧ A.CapturesHierarchy P ∧
                    (∀ X, A.size X ≤ T) ∧
                    (∀ j e, A.badMass e (labelCell (f e) j) q δraw < δraw) ∧
                    (c : ℝ) * (T ^ 3 : ℕ) ≤ ν * (n : ℝ) ^ 3 ∧
                    (∀ e p, (relation P p e.val).Nonempty → ∀ j,
                      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
                        (relation P p e.val) (FaceTest q e)
                        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
                          (relation P p e.val)) γ) ∧
                    (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤
                      (n : ℝ) ^ 3 / 2 * (∑ j, Real.sqrt
                        (A.profileEnergy e (labelCell (f e) j) -
                          (P.asFacePartition (k := 3)).profileEnergy e (labelCell (f e) j))) +
                        (c : ℝ) * (T ^ 3 : ℕ) / 2) := by
  have hρ := rankTwoTripleDensityFloor_pos ha2 hσ
  obtain ⟨δraw, hδraw, hbefore⟩ :=
    exists_cardinal_uniform_energy_cost_rebalance.{u, v, 0, 0}
      c 3 hc (by decide) hγ hν hρ
  refine ⟨δraw, hδraw, ?_⟩
  intro q t hq
  obtain ⟨T, hT, hrefine⟩ :=
    exists_cardinal_uniform_hierarchy_face_refinement_bound.{u, v} 3 t c q a hδraw
  obtain ⟨N, hN, hround, hbuild⟩ := hbefore (T ^ 3) q t
  refine ⟨T, hT, N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV instNonempty hsize P hbalance f
  obtain ⟨A, hAP, hcapture, hsizeA, hweak⟩ := hrefine I hI V P f
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have hlocal (e : Face 3 I) :
      ∃ g : LocalVertices V e.val → Fin c,
        (∀ p, ((P.asFacePartition (k := 3)).cell e p).Nonempty → ∀ j,
          RegularOn (labelCell g j) ((P.asFacePartition (k := 3)).cell e p) (FaceTest q e)
            (relativeDensity (labelCell g j) ((P.asFacePartition (k := 3)).cell e p)) γ) ∧
        ((changedLabels (f e) g).card : ℝ) ≤
          (n : ℝ) ^ 3 / 2 * (∑ j, Real.sqrt
            (A.profileEnergy e (labelCell (f e) j) -
              (P.asFacePartition (k := 3)).profileEnergy e (labelCell (f e) j))) +
            (c : ℝ) * (T ^ 3 : ℕ) / 2 := by
    obtain ⟨parent, hparent⟩ := hAP.exists_profile_parent e
    have hlabels : Fintype.card (A.Profile e) ≤ T ^ 3 := by
      exact A.profile_card_le hsizeA e
    have hvolume (p : (P.asFacePartition (k := 3)).Profile e)
        (hp : (labelCell ((P.asFacePartition (k := 3)).profile e) p).Nonempty) :
        rankTwoTripleDensityFloor (a 2) σ * (n : ℝ) ^ 3 ≤
          (labelCell ((P.asFacePartition (k := 3)).profile e) p).card := by
      rw [labelCell_profile] at hp ⊢
      exact hbalance.rankThree_encoded_cell_volume ha1 ha2 hσ hsize e p hp
    have hbad (j : Fin c) :
        ((irregularCellAssignments (A.profile e) (f e) (fun _ => FaceTest q e) δraw j).card : ℝ) ≤
          δraw * (n : ℝ) ^ 3 := by
      have hcardX : Fintype.card (LocalVertices V e.val) = n ^ 3 := by
        simpa only [e.property] using LocalVertices.card_eq_pow hsize e.val
      have hb := (hweak j e).le
      rw [badMass_eq_irregularAssignments_card_div, hcardX, Nat.cast_pow] at hb
      apply (div_le_iff₀ (pow_pos hnpos 3)).mp
      simpa only [irregularCellAssignments, irregularAssignments] using hb
    have hgap (j : Fin c) :
        A.profileEnergy e (labelCell (f e) j) -
          (P.asFacePartition (k := 3)).profileEnergy e (labelCell (f e) j) ≤
          (Real.sqrt (A.profileEnergy e (labelCell (f e) j) -
            (P.asFacePartition (k := 3)).profileEnergy e (labelCell (f e) j))) ^ 2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr (hAP.profileEnergy_mono e _))]
    have hstep := hbuild I hI n hn V hsize e ((P.asFacePartition (k := 3)).Profile e) (A.Profile e)
      ((P.asFacePartition (k := 3)).profile e) (A.profile e) parent hparent hlabels hvolume
      (by intro p; simpa only [labelCell_profile] using A.cell_isFaceTest_one (by decide) e p)
      (by
        intro p _
        simpa only [labelCell_profile] using
          ((P.asFacePartition (k := 3)).cell_isFaceTest_one (by decide) e p).of_one hq)
      (f e) hbad
      (fun j => Real.sqrt (A.profileEnergy e (labelCell (f e) j) -
        (P.asFacePartition (k := 3)).profileEnergy e (labelCell (f e) j)))
      (fun _ => Real.sqrt_nonneg _) hgap
    simpa only [labelCell_profile] using hstep
  choose g hregular hedit using hlocal
  refine ⟨A, g, hAP, hcapture, hsizeA, hweak, hround n hn, ?_, hedit⟩
  intro e p hp j
  obtain ⟨z, hz⟩ := exists_asFacePartition_cell_eq_relation (k := 3) P (by decide) e p hp
  have hreg : RegularOn (labelCell (g e) j) (relation P p e.val) (FaceTest q e)
      (relativeDensity (labelCell (g e) j) (relation P p e.val)) γ := by
    rw [← hz]
    exact hregular e z (by simpa only [hz] using hp) j
  have hfiltered := regularOn_filter_colour_of_regularOn (g e) j
    (relation P p e.val) (FaceTest q e) γ hreg
  exact hfiltered

/-- From an arbitrary original triple source, either a genuine bounded
refinement has a strict average family-energy increment, or an actual
source regular on every boundary of the unchanged pair hierarchy has the
prescribed total edit budget. The small-energy case is an output branch,
not a hypothesis. -/
theorem exists_rankThree_source_or_average_energy_increment
    (c : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    {σ γ ν : ℝ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ δraw : ℝ, 0 < δraw ∧ ∀ q t : ℕ, 0 < q →
      ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ P : Labeling V 2 a, BalancedProfiles P σ →
                ∀ f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c,
                  ∃ A : FacePartition 3 I V,
                    A.Refines (P.asFacePartition (k := 3)) ∧ A.CapturesHierarchy P ∧
                    (∀ X, A.size X ≤ T) ∧
                    (∀ j e, A.badMass e (labelCell (f e) j) q δraw < δraw) ∧
                    ((ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face 3 I) <
                        A.familyEnergy (fun j e => labelCell (f e) j) -
                          hierarchyColourEnergy P f ∨
                      ∃ g : ∀ e : Face 3 I, LocalVertices V e.val → Fin c,
                        (∀ e p, (relation P p e.val).Nonempty → ∀ j,
                          RegularOn ((relation P p e.val).filter (fun x => g e x = j))
                            (relation P p e.val) (FaceTest q e)
                            (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
                              (relation P p e.val)) γ) ∧
                        (∑ e, ((changedLabels (f e) (g e)).card : ℝ)) ≤
                          ν * Fintype.card (Face 3 I) * (n : ℝ) ^ 3) := by
  obtain ⟨δraw, hδraw, hparams⟩ :=
    exists_rankThree_source_with_energy_cost.{u, v} c a hc ha1 ha2 hσ hγ hν
  refine ⟨δraw, hδraw, ?_⟩
  intro q t hq
  obtain ⟨T, hT, N, hN, hbuild⟩ := hparams q t hq
  refine ⟨T, hT, N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV instNonempty hsize P hbalance f
  obtain ⟨A, g, hAP, hcapture, hsizeA, hweak, hround, hreg, hedit⟩ :=
    hbuild I hI n hn V hsize P hbalance f
  refine ⟨A, hAP, hcapture, hsizeA, hweak, ?_⟩
  by_cases hgap : A.familyEnergy (fun j e => labelCell (f e) j) -
      hierarchyColourEnergy P f ≤ (ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face 3 I)
  · right
    refine ⟨g, hreg, ?_⟩
    apply sum_family_edits_le_of_average_gap
      (fun e j => A.profileEnergy e (labelCell (f e) j) -
        (P.asFacePartition (k := 3)).profileEnergy e (labelCell (f e) j))
      (fun e j => sub_nonneg.mpr (hAP.profileEnergy_mono e _))
      (fun e => ((changedLabels (f e) (g e)).card : ℝ))
      hν.le (pow_nonneg (Nat.cast_nonneg _) 3) (T ^ 3) ?_ hround hedit
    have hsum := sum_profileEnergy_gap_eq_hierarchy (k := 3) P A (by decide) f
    refine hsum.le.trans ?_
    convert hgap using 1
    apply congrArg (fun E => A.familyEnergy E - hierarchyColourEnergy P f)
    funext j e
    ext x
    simp only [mem_labelCell]
  · left
    have hgain := lt_of_not_ge hgap
    convert hgain using 1
    apply congrArg (fun E => A.familyEnergy E - hierarchyColourEnergy P f)
    funext j e
    ext x
    simp only [mem_labelCell]

end SingletonTransfer.Regularity.ComplexPartition
