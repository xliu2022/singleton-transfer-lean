module

public import SingletonTransfer.Regularity.CardinalUniformFiberColourApproximation
public import SingletonTransfer.Regularity.RankTwoBoundaryVolumes
public import SingletonTransfer.Regularity.RankDecodedApproximation
public import SingletonTransfer.Regularity.ApproxEquitableCells
public import SingletonTransfer.Regularity.RankProfileBalance

/-!
# Actual rank-three extension with a source tolerance chosen first

The source tolerance depends only on the old and new top colour counts and
the desired rank-three regularity. The pair alphabet, profile balance,
tests and numerical index bound are supplied later. Actual sharp triple
volumes follow from the unchanged pair hierarchy, so no local volume or
local realizability is supplied by the caller.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- A genuine rank-three extension of the same regular balanced pair
hierarchy. The source tolerance is fixed before all lower-rank data and
concentration parameters. One later cutoff works for every index type
with the prescribed cardinality bound. Only the new rank is charged to
the profile-balance budget. -/
theorem exists_rankThree_colour_approximation_before_index_tests
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δsrc : ℝ, 0 < δsrc ∧
      ∀ (a : ℕ → ℕ) (δ : ℕ → ℝ),
        a 1 = 1 → 0 < a 2 → a 3 = M → 0 ≤ δ 2 → δ 3 = γ →
        ∀ (q t : ℕ), 0 < q → ∀ σ : ℝ, σ < 1 →
          ∃ N : ℕ, 0 < N ∧
            ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
            ∀ n : ℕ, N ≤ n →
              ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
                (∀ i, Fintype.card (V i) = n) →
                ∀ σ' : ℝ,
                  σ + ((Fintype.card I).choose 3 : ℝ) * δ 3 *
                    Fintype.card (Profile I 3 a) ≤ σ' →
                  ∀ P : Labeling V 2 a,
                    RegularCells P (fun _ => q) δ → BalancedProfiles P σ →
                    ∀ f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c,
                      (∀ e p, (relation P p e.val).Nonempty → ∀ i,
                        RegularOn ((relation P p e.val).filter (fun x => f e x = i))
                          (relation P p e.val) (FacePartition.FaceTest q e)
                          (relativeDensity ((relation P p e.val).filter (fun x => f e x = i))
                            (relation P p e.val)) δsrc) →
                      ∃ (Q : Labeling V 3 a)
                        (decode : ∀ e : Face 3 I, Profile e.val 2 a → Fin (a 3) → Fin c),
                        Q.truncate (by decide : 2 ≤ 3) = P ∧
                        RegularCells Q (fun _ => q) δ ∧ ApproxEquitableCells Q δ ∧
                        BalancedProfiles Q σ' ∧
                        (∀ e p j, ((relation P p e.val).filter
                          (fun x => Q.topLabel e x = j)).card =
                            equitableTarget (relation P p e.val).card (a 3) j) ∧
                        (∀ e p, (((relation P p e.val).filter
                          (fun x => f e x ≠ decode e (restrictProfile p e.val)
                            (Q.topLabel e x))).card : ℝ) ≤
                              (2 * c / a 3 : ℝ) * (relation P p e.val).card) ∧
                        (∀ e, ((changedLabels (f e) (fun x =>
                          decode e (ofAssignment (P.restrict e.val) x)
                            (Q.topLabel e x))).card : ℝ) ≤
                              (2 * c / a 3 : ℝ) * Fintype.card (LocalVertices V e.val)) := by
  obtain ⟨δsrc, hδsrc, hbefore⟩ :=
    RandomSplit.exists_fiber_colour_approximation_before_index_tests.{u, v, u}
      c M hc hM hγ
  refine ⟨δsrc, hδsrc, ?_⟩
  intro a δ ha1 ha2 ha3 hδ2 hδ3 q t hq σ hσ
  have hatop : 0 < a 3 := by simpa only [ha3] using hM
  have hnew : 0 < δ 3 := by simpa only [hδ3] using hγ
  have ha : ∀ j ∈ Finset.Icc 2 3, 0 < a j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    by_cases h : j = 2
    · simpa only [h] using ha2
    · have h : j = 3 := by omega
      simpa only [h] using hatop
  rw [← ha3, ← hδ3] at hbefore
  let ρ := rankTwoTripleDensityFloor (a 2) σ
  have hρ : 0 < ρ := rankTwoTripleDensityFloor_pos ha2 hσ
  obtain ⟨N, hN, hsplit⟩ := hbefore 3 q t (by decide) ρ hρ
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV instNonempty hsize σ' hbalanceBudget
    P hreg hbalance f hsource
  let instRankThreeColourIndexDecEq : DecidableEq I := Classical.decEq I
  have hlocal (e : Face 3 I) :
      ∃ (L : LocalVertices V e.val → Fin (a 3))
        (decode : Profile e.val 2 a → Fin (a 3) → Fin c),
        (∀ p : Profile I 2 a, ∀ j : Fin (a 3),
          ((relation P p e.val).filter (fun x => L x = j)).card =
            equitableTarget (relation P p e.val).card (a 3) j) ∧
        (∀ p : Profile I 2 a, (relation P p e.val).Nonempty → ∀ j : Fin (a 3),
          RegularOn ((relation P p e.val).filter (fun x => L x = j))
            (relation P p e.val) (FacePartition.FaceTest q e)
            ((a 3 : ℝ)⁻¹) (δ 3)) ∧
        (∀ p : Profile I 2 a, (((relation P p e.val).filter
          (fun x => f e x ≠ decode (restrictProfile p e.val) (L x))).card : ℝ) ≤
            (2 * c / a 3 : ℝ) * (relation P p e.val).card) := by
    have hlarge (p : Profile e.val 2 a)
        (hp : (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty) :
        ρ * (n : ℝ) ^ 3 ≤
          (labelCell (ofAssignment (P.restrict e.val)) p).card := by
      have h := (hbalance.rankTwo_triple_labelCell_volume ha1 ha2 hσ hsize e p).1
      exact h
    have hsourceLocal (p : Profile e.val 2 a)
        (hp : (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty) (i : Fin c) :
        RegularOn ((labelCell (ofAssignment (P.restrict e.val)) p).filter
          (fun x => f e x = i)) (labelCell (ofAssignment (P.restrict e.val)) p)
          (FacePartition.FaceTest q e)
          (relativeDensity ((labelCell (ofAssignment (P.restrict e.val)) p).filter
            (fun x => f e x = i)) (labelCell (ofAssignment (P.restrict e.val)) p)) δsrc := by
      have hp' : (fiber (P.restrict e.val) p).Nonempty := by
        simpa only [local_labelCell_eq_fiber] using hp
      obtain ⟨x, hx⟩ := exists_global_profile_of_local_fiber_nonempty P e.val p hp'
      have hcell : labelCell (ofAssignment (P.restrict e.val)) p =
          relation P (ofAssignment P x) e.val := by
        rw [← hx, local_labelCell_eq_fiber, fiber_restrict_eq_relation]
      simpa only [hcell] using hsource e (ofAssignment P x)
        (by simpa only [hcell] using hp) i
    obtain ⟨L, decode, hsizeL, hregL, _, heditL⟩ :=
      hsplit I hI n hn V (fun i => (hsize i).le) e (Profile e.val 2 a)
        (ofAssignment (P.restrict e.val)) (f e) hlarge hsourceLocal
    have hcell (p : Profile I 2 a) :
        labelCell (ofAssignment (P.restrict e.val)) (restrictProfile p e.val) =
          relation P p e.val :=
      (local_labelCell_eq_fiber P e.val (restrictProfile p e.val)).trans
        (fiber_restrict_eq_relation P p e.val)
    refine ⟨L, decode, ?_, ?_, ?_⟩
    · intro p j
      simpa only [hcell p] using hsizeL (restrictProfile p e.val) j
    · intro p hp j
      simpa only [hcell p] using hregL (restrictProfile p e.val)
        (by simpa only [hcell p] using hp) j
    · intro p
      simpa only [hcell p] using heditL (restrictProfile p e.val)
  choose L decode hLsize hLreg hLedit using hlocal
  have hQreg : RegularCells (P.extend L) (fun _ => q) δ :=
    RegularCells.extend P L (fun _ => q) δ hreg (fun p e j hp => hLreg e p hp j)
  have hδall : ∀ j ∈ Finset.Icc 2 3, 0 ≤ δ j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    by_cases h : j = 2
    · simpa only [h] using hδ2
    · have h : j = 3 := by omega
      simpa only [h] using hnew.le
  have hQbalance : BalancedProfiles (P.extend L) σ' :=
    balancedProfiles_succ_of_regularCells (P.extend L) (fun _ => q) δ (by decide) hatop
      (fun _ _ => hq) hnew.le hQreg
      (by simpa only [Labeling.truncate_extend] using hbalance) hbalanceBudget
  refine ⟨P.extend L, decode, P.truncate_extend L, hQreg,
    hQreg.approxEquitableCells ha (fun _ _ _ => hq) hδall, hQbalance, ?_, ?_, ?_⟩
  · intro e p j
    simpa only [Labeling.topLabel_extend] using hLsize e p j
  · intro e p
    simpa only [Labeling.topLabel_extend] using hLedit e p
  · apply decoded_rank_edit_bound P (P.extend L) f decode
    intro e p
    simpa only [Labeling.topLabel_extend] using hLedit e p

end SingletonTransfer.Regularity.ComplexPartition
