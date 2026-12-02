module

public import SingletonTransfer.Regularity.ExplicitCardinalEnergyCost
public import SingletonTransfer.Regularity.GeneralRankSourceEnergyAlternative

/-! Fixed numerical contracts separate the actual source geometry from computation of its bounds. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open scoped BigOperators
open FacePartition WeightedKernel Reduced.Sampling
universe u v w z
attribute [local instance] Classical.propDecidable

def CardinalEnergyCostAt (c k L s t : ℕ) (γ ν ρcoarse δ : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧
        (∀ n : ℕ, N ≤ n → (c : ℝ) * L ≤ ν * (n : ℝ) ^ k) ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (e : Face k I) (A : Type w) (B : Type z) [Fintype A] [Fintype B]
                (coarse : LocalVertices V e.val → A) (fine : LocalVertices V e.val → B)
                (parent : B → A),
                (∀ x, coarse x = parent (fine x)) → Fintype.card B ≤ L →
                (∀ α, (labelCell coarse α).Nonempty →
                  ρcoarse * (n : ℝ) ^ k ≤ (labelCell coarse α).card) →
                (∀ β, FaceTest 1 e (labelCell fine β)) →
                (∀ α, (labelCell coarse α).Nonempty → FaceTest s e (labelCell coarse α)) →
                ∀ f : LocalVertices V e.val → Fin c,
                  (∀ j, ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
                    δ * (n : ℝ) ^ k) →
                  ∀ ε : Fin c → ℝ, (∀ j, 0 ≤ ε j) →
                    (∀ j, partitionEnergy (uniformWeight (LocalVertices V e.val)) fine
                        (indicator (labelCell f j)) -
                      partitionEnergy (uniformWeight (LocalVertices V e.val)) coarse
                        (indicator (labelCell f j)) ≤ (ε j) ^ 2) →
                    ∃ g : LocalVertices V e.val → Fin c,
                      (∀ α, (labelCell coarse α).Nonempty → ∀ j,
                        RegularOn (labelCell g j) (labelCell coarse α) (FaceTest s e)
                          (relativeDensity (labelCell g j) (labelCell coarse α)) γ) ∧
                      ((changedLabels f g).card : ℝ) ≤
                        (n : ℝ) ^ k / 2 * (∑ j, ε j) + (c : ℝ) * L / 2

namespace ComplexPartition

open PartiteComplex

def HierarchyFaceRefinementAt (k t c q T : ℕ) (a : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (P : Labeling V (k - 1) a)
          (f : ∀ e : Face k I, LocalVertices V e.val → Fin c),
          ∃ A : FacePartition k I V,
            A.Refines P.asFacePartition ∧ A.CapturesHierarchy P ∧
            (∀ X, A.size X ≤ T) ∧
            ∀ j e, A.badMass e (labelCell (f e) j) q δ < δ

theorem rank_source_with_energy_cost_of_bounds
    (k c q t T : ℕ) (a : ℕ → ℕ) (hq : 0 < q) (hk : 2 ≤ k)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (k-1), 0 < a j)
    {σ γ ν δraw : ℝ} (hσ : σ < 1) (hT : 0 < T)
    (hrefine : HierarchyFaceRefinementAt.{u,v} k t c q T a δraw)
    (hbefore : CardinalEnergyCostAt.{u,v,0,0} c k (T^k) q t γ ν
      (boundedProfileDensityFloor t (k-1) a σ) δraw) :
    0 < T ∧ ∃ N : ℕ, 0 < N ∧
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
  obtain ⟨N, hN, hround, hbuild⟩ := hbefore
  refine ⟨hT, N, hN, ?_⟩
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


end ComplexPartition
end SingletonTransfer.Regularity
