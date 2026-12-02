module

public import SingletonTransfer.Regularity.CardinalUniformFiberColourApproximation
public import SingletonTransfer.Regularity.GeneralEncodedBoundary
public import SingletonTransfer.Regularity.GeneralRankColourExtension

/-!
# General rank extension with its source tolerance chosen first

A single source tolerance depends only on the old and new top colour
counts and the requested new-cell error. Rank, every lower alphabet,
tests, numerical index bound and old balance are supplied later. A common
cutoff then works for every actual index type below the bound. The same
actual extension preserves the entire lower hierarchy and has exact new
cell sizes, requested regularity and the paid profile-balance bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- General-rank source approximation with a source tolerance chosen
before all lower-rank data. The regular balanced prefix is retained
exactly; no old-rank counting budget is charged again. -/
theorem exists_rank_colour_approximation_before_rank_index_tests
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∀ r : ℕ, 1 ≤ r →
      ∀ (a : ℕ → ℕ) (δ : ℕ → ℝ),
        a 1 = 1 → (∀ j ∈ Finset.Icc 2 r, 0 < a j) → a (r + 1) = M →
        (∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j) → δ (r + 1) = γ →
        ∀ q t : ℕ, 0 < q → ∀ σ : ℝ, σ < 1 →
          ∃ N : ℕ, 0 < N ∧
            ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
              ∀ n : ℕ, N ≤ n →
                ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
                  (∀ i, Fintype.card (V i) = n) →
                  ∀ σ' : ℝ,
                    σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
                      Fintype.card (Profile I (r + 1) a) ≤ σ' →
                    ∀ P : Labeling V r a,
                      RegularCells P (fun _ => q) δ → BalancedProfiles P σ →
                      ∀ f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c,
                        (∀ e p, (relation P p e.val).Nonempty → ∀ i,
                          RegularOn ((relation P p e.val).filter (fun x => f e x = i))
                            (relation P p e.val) (FacePartition.FaceTest q e)
                            (relativeDensity ((relation P p e.val).filter
                              (fun x => f e x = i)) (relation P p e.val)) δsrc) →
                        ∃ (Q : Labeling V (r + 1) a)
                          (decode : ∀ e : Face (r + 1) I,
                            Profile e.val r a → Fin (a (r + 1)) → Fin c),
                          Q.truncate (Nat.le_succ r) = P ∧
                          RegularCells Q (fun _ => q) δ ∧ ApproxEquitableCells Q δ ∧
                          BalancedProfiles Q σ' ∧
                          (∀ e p j, ((relation P p e.val).filter
                            (fun x => Q.topLabel e x = j)).card =
                              equitableTarget (relation P p e.val).card (a (r + 1)) j) ∧
                          (∀ e p, (((relation P p e.val).filter
                            (fun x => f e x ≠ decode e (restrictProfile p e.val)
                              (Q.topLabel e x))).card : ℝ) ≤
                                (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card) ∧
                          (∀ e, ((changedLabels (f e) (fun x =>
                            decode e (ofAssignment (P.restrict e.val) x)
                              (Q.topLabel e x))).card : ℝ) ≤
                                (2 * c / a (r + 1) : ℝ) *
                                  Fintype.card (LocalVertices V e.val)) := by
  obtain ⟨δsrc, hδsrc, hbefore⟩ :=
    RandomSplit.exists_fiber_colour_approximation_before_index_tests.{u, v, u}
      c M hc hM hγ
  refine ⟨δsrc, hδsrc, ?_⟩
  intro r hr a δ ha1 haold hatop_eq hδ hnew_eq q t hq σ hσ
  have hatop : 0 < a (r + 1) := by simpa only [hatop_eq] using hM
  have hnew : 0 < δ (r + 1) := by simpa only [hnew_eq] using hγ
  have ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j := by
    intro j hj
    by_cases hjr : j ≤ r
    · exact haold j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hjr⟩)
    · have hjtop : j = r + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
      simpa only [hjtop] using hatop
  rw [← hatop_eq, ← hnew_eq] at hbefore
  let ρ : ℝ := boundedProfileDensityFloor t r a σ
  have hρ : 0 < ρ := boundedProfileDensityFloor_pos t r a ha1 haold hσ
  obtain ⟨N, hN, hsplit⟩ := hbefore (r + 1) q t (by omega) ρ hρ
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV instNonempty hsize σ' hbalanceBudget
    P hreg hbalance f hsource
  let instGeneralRankColourDecEq : DecidableEq I := Classical.decEq I
  have hρI : ρ ≤ (1 - σ) / Fintype.card (Profile I r a) :=
    boundedProfileDensityFloor_le_of_index_bound a hI ha1 haold hσ
  have hlocal (e : Face (r + 1) I) :
      ∃ (L : LocalVertices V e.val → Fin (a (r + 1)))
        (decode : Profile e.val r a → Fin (a (r + 1)) → Fin c),
        (∀ p : Profile I r a, ∀ j : Fin (a (r + 1)),
          ((relation P p e.val).filter (fun x => L x = j)).card =
            equitableTarget (relation P p e.val).card (a (r + 1)) j) ∧
        (∀ p : Profile I r a, (relation P p e.val).Nonempty → ∀ j : Fin (a (r + 1)),
          RegularOn ((relation P p e.val).filter (fun x => L x = j))
            (relation P p e.val) (FacePartition.FaceTest q e)
            ((a (r + 1) : ℝ)⁻¹) (δ (r + 1))) ∧
        (∀ p : Profile I r a, (((relation P p e.val).filter
          (fun x => f e x ≠ decode (restrictProfile p e.val) (L x))).card : ℝ) ≤
            (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card) := by
    have hlarge (p : Profile e.val r a)
        (hp : (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty) :
        ρ * (n : ℝ) ^ (r + 1) ≤
          (labelCell (ofAssignment (P.restrict e.val)) p).card := by
      apply (mul_le_mul_of_nonneg_right hρI (by positivity)).trans
      simpa only [e.property] using hbalance.local_labelCell_volume_pow hsize e.val p hp
    have hsourceLocal (p : Profile e.val r a)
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
      hsplit I hI n hn V (fun i => (hsize i).le) e (Profile e.val r a)
        (ofAssignment (P.restrict e.val)) (f e) hlarge hsourceLocal
    have hcell (p : Profile I r a) :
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
  exact exists_rank_extension_of_local_colour_approximations hr ha hq hδ hnew
    hbalanceBudget P hreg hbalance f hlocal

end SingletonTransfer.Regularity.ComplexPartition
