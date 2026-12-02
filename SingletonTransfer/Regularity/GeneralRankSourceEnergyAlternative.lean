module

public import SingletonTransfer.Regularity.RankThreeSourceEnergyAlternative
public import SingletonTransfer.Regularity.GeneralEncodedBoundary

/-!
# Actual arbitrary-rank source success or an average energy increment

The source and every raw refinement are constructed on the actual current
hierarchy. The index bound and old alphabet fix a uniform profile-volume
floor. All further cutoffs precede the actual index type, classes and
source. The high-gap threshold depends only on the edit budget and the
source colour count; it is independent of the current alphabet and index
count. This supplies the source half of a general geometric iteration.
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
index type, vertex classes, balanced lower hierarchy, and original source. -/
theorem exists_rank_source_with_energy_cost
    (k c t : ℕ) (a : ℕ → ℕ) (hk : 2 ≤ k) (hc : 0 < c) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 (k - 1), 0 < a j)
    {σ γ ν : ℝ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ δraw : ℝ, 0 < δraw ∧ ∀ q : ℕ, 0 < q →
      ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ P : Labeling V (k - 1) a, BalancedProfiles P σ →
                ∀ f : ∀ e : Face k I, LocalVertices V e.val → Fin c,
                  ∃ (A : FacePartition k I V)
                    (g : ∀ e : Face k I, LocalVertices V e.val → Fin c),
                    A.Refines (P.asFacePartition (k := k)) ∧ A.CapturesHierarchy P ∧
                    (∀ X, A.size X ≤ T) ∧
                    (∀ j e, A.badMass e (labelCell (f e) j) q δraw < δraw) ∧
                    (c : ℝ) * (T ^ k : ℕ) ≤ ν * (n : ℝ) ^ k ∧
                    (∀ e p, (relation P p e.val).Nonempty → ∀ j,
                      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
                        (relation P p e.val) (FaceTest q e)
                        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
                          (relation P p e.val)) γ) ∧
                    (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤
                      (n : ℝ) ^ k / 2 * (∑ j, Real.sqrt
                        (A.profileEnergy e (labelCell (f e) j) -
                          (P.asFacePartition (k := k)).profileEnergy e (labelCell (f e) j))) +
                        (c : ℝ) * (T ^ k : ℕ) / 2) := by
  have hρ := boundedProfileDensityFloor_pos t (k - 1) a ha1 ha hσ
  obtain ⟨δraw, hδraw, hbefore⟩ :=
    exists_cardinal_uniform_energy_cost_rebalance.{u, v, 0, 0}
      c k hc (by omega) hγ hν hρ
  refine ⟨δraw, hδraw, ?_⟩
  intro q hq
  obtain ⟨T, hT, hrefine⟩ :=
    exists_cardinal_uniform_hierarchy_face_refinement_bound.{u, v} k t c q a hδraw
  obtain ⟨N, hN, hround, hbuild⟩ := hbefore (T ^ k) q t
  refine ⟨T, hT, N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV instNonempty hsize P hbalance f
  obtain ⟨A, hAP, hcapture, hsizeA, hweak⟩ := hrefine I hI V P f
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have hlocal (e : Face k I) :
      ∃ g : LocalVertices V e.val → Fin c,
        (∀ p, ((P.asFacePartition (k := k)).cell e p).Nonempty → ∀ j,
          RegularOn (labelCell g j) ((P.asFacePartition (k := k)).cell e p) (FaceTest q e)
            (relativeDensity (labelCell g j) ((P.asFacePartition (k := k)).cell e p)) γ) ∧
        ((changedLabels (f e) g).card : ℝ) ≤
          (n : ℝ) ^ k / 2 * (∑ j, Real.sqrt
            (A.profileEnergy e (labelCell (f e) j) -
              (P.asFacePartition (k := k)).profileEnergy e (labelCell (f e) j))) +
            (c : ℝ) * (T ^ k : ℕ) / 2 := by
    obtain ⟨parent, hparent⟩ := hAP.exists_profile_parent e
    have hlabels : Fintype.card (A.Profile e) ≤ T ^ k := by
      exact A.profile_card_le hsizeA e
    have hvolume (p : (P.asFacePartition (k := k)).Profile e)
        (hp : (labelCell ((P.asFacePartition (k := k)).profile e) p).Nonempty) :
        boundedProfileDensityFloor t (k - 1) a σ * (n : ℝ) ^ k ≤
          (labelCell ((P.asFacePartition (k := k)).profile e) p).card := by
      rw [labelCell_profile] at hp ⊢
      exact hbalance.encoded_cell_volume_of_index_bound (by omega) hI ha1 ha hσ hsize e p hp
    have hbad (j : Fin c) :
        ((irregularCellAssignments (A.profile e) (f e) (fun _ => FaceTest q e) δraw j).card : ℝ) ≤
          δraw * (n : ℝ) ^ k := by
      have hcardX : Fintype.card (LocalVertices V e.val) = n ^ k := by
        simpa only [e.property] using LocalVertices.card_eq_pow hsize e.val
      have hb := (hweak j e).le
      rw [badMass_eq_irregularAssignments_card_div, hcardX, Nat.cast_pow] at hb
      apply (div_le_iff₀ (pow_pos hnpos k)).mp
      simpa only [irregularCellAssignments, irregularAssignments] using hb
    have hgap (j : Fin c) :
        A.profileEnergy e (labelCell (f e) j) -
          (P.asFacePartition (k := k)).profileEnergy e (labelCell (f e) j) ≤
          (Real.sqrt (A.profileEnergy e (labelCell (f e) j) -
            (P.asFacePartition (k := k)).profileEnergy e (labelCell (f e) j))) ^ 2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr (hAP.profileEnergy_mono e _))]
    have hstep := hbuild I hI n hn V hsize e ((P.asFacePartition (k := k)).Profile e) (A.Profile e)
      ((P.asFacePartition (k := k)).profile e) (A.profile e) parent hparent hlabels hvolume
      (by intro p; simpa only [labelCell_profile] using A.cell_isFaceTest_one (by omega) e p)
      (by
        intro p _
        simpa only [labelCell_profile] using
          ((P.asFacePartition (k := k)).cell_isFaceTest_one (by omega) e p).of_one hq)
      (f e) hbad
      (fun j => Real.sqrt (A.profileEnergy e (labelCell (f e) j) -
        (P.asFacePartition (k := k)).profileEnergy e (labelCell (f e) j)))
      (fun _ => Real.sqrt_nonneg _) hgap
    simpa only [labelCell_profile] using hstep
  choose g hregular hedit using hlocal
  refine ⟨A, g, hAP, hcapture, hsizeA, hweak, hround n hn, ?_, hedit⟩
  intro e p hp j
  obtain ⟨z, hz⟩ := exists_asFacePartition_cell_eq_relation (k := k) P (by omega) e p hp
  have hreg : RegularOn (labelCell (g e) j) (relation P p e.val) (FaceTest q e)
      (relativeDensity (labelCell (g e) j) (relation P p e.val)) γ := by
    rw [← hz]
    exact hregular e z (by simpa only [hz] using hp) j
  have hfiltered := regularOn_filter_colour_of_regularOn (g e) j
    (relation P p e.val) (FaceTest q e) γ hreg
  exact hfiltered

/-- From an arbitrary original source of rank k, either a genuine bounded
refinement has a strict average family-energy increment, or an actual
source regular on every boundary of the unchanged lower hierarchy has the
prescribed total edit budget. The small-energy case is an output branch,
not a hypothesis. -/
theorem exists_rank_source_or_average_energy_increment
    (k c t : ℕ) (a : ℕ → ℕ) (hk : 2 ≤ k) (hc : 0 < c) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 (k - 1), 0 < a j)
    {σ γ ν : ℝ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ δraw : ℝ, 0 < δraw ∧ ∀ q : ℕ, 0 < q →
      ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ P : Labeling V (k - 1) a, BalancedProfiles P σ →
                ∀ f : ∀ e : Face k I, LocalVertices V e.val → Fin c,
                  ∃ A : FacePartition k I V,
                    A.Refines (P.asFacePartition (k := k)) ∧ A.CapturesHierarchy P ∧
                    (∀ X, A.size X ≤ T) ∧
                    (∀ j e, A.badMass e (labelCell (f e) j) q δraw < δraw) ∧
                    ((ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face k I) <
                        A.familyEnergy (fun j e => labelCell (f e) j) -
                          hierarchyColourEnergy P f ∨
                      ∃ g : ∀ e : Face k I, LocalVertices V e.val → Fin c,
                        (∀ e p, (relation P p e.val).Nonempty → ∀ j,
                          RegularOn ((relation P p e.val).filter (fun x => g e x = j))
                            (relation P p e.val) (FaceTest q e)
                            (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
                              (relation P p e.val)) γ) ∧
                        (∑ e, ((changedLabels (f e) (g e)).card : ℝ)) ≤
                          ν * Fintype.card (Face k I) * (n : ℝ) ^ k) := by
  obtain ⟨δraw, hδraw, hparams⟩ :=
    exists_rank_source_with_energy_cost.{u, v} k c t a hk hc ha1 ha hσ hγ hν
  refine ⟨δraw, hδraw, ?_⟩
  intro q hq
  obtain ⟨T, hT, N, hN, hbuild⟩ := hparams q hq
  refine ⟨T, hT, N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV instNonempty hsize P hbalance f
  obtain ⟨A, g, hAP, hcapture, hsizeA, hweak, hround, hreg, hedit⟩ :=
    hbuild I hI n hn V hsize P hbalance f
  refine ⟨A, hAP, hcapture, hsizeA, hweak, ?_⟩
  by_cases hgap : A.familyEnergy (fun j e => labelCell (f e) j) -
      hierarchyColourEnergy P f ≤ (ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face k I)
  · right
    refine ⟨g, hreg, ?_⟩
    apply sum_family_edits_le_of_average_gap
      (fun e j => A.profileEnergy e (labelCell (f e) j) -
        (P.asFacePartition (k := k)).profileEnergy e (labelCell (f e) j))
      (fun e j => sub_nonneg.mpr (hAP.profileEnergy_mono e _))
      (fun e => ((changedLabels (f e) (g e)).card : ℝ))
      hν.le (pow_nonneg (Nat.cast_nonneg _) k) (T ^ k) ?_ hround hedit
    have hsum := sum_profileEnergy_gap_eq_hierarchy (k := k) P A (by omega) f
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
