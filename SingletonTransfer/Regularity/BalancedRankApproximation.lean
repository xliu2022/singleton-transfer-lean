module

public import SingletonTransfer.Regularity.RankDecodedApproximation
public import SingletonTransfer.Regularity.BalancedProfileEdits
public import SingletonTransfer.Regularity.ApproxEquitableCells
public import SingletonTransfer.Regularity.RankProfileBalance

/-!
# Adding an approximate layer after lower-label edits

Transferred profile balance supplies the actual boundary volumes needed by
colour approximation. The existing lower ranks need only regularity and
balance; neither exact integer equitability nor a fresh counting budget for
the existing lower-rank errors is required. The new rank itself has exact quotient-and-
remainder sizes. The entire output hierarchy is approximately equitable and
retains balance after paying only the new rank's counting error.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- Transferred global profile balance gives actual local boundary volumes,
without reapplying a counting lemma to the current regularity errors. -/
theorem BalancedProfiles.local_labelCell_volume_pow
    {I : Type u} [Fintype I] {V : I → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {s : ℕ} {a : ℕ → ℕ}
    {P : Labeling V s a} {σ : ℝ} (h : BalancedProfiles P σ)
    {n : ℕ} (hsize : ∀ i, Fintype.card (V i) = n)
    (X : Finset I) (p : Profile X s a)
    (hp : (labelCell (ofAssignment (P.restrict X)) p).Nonempty) :
    ((1 - σ) / Fintype.card (Profile I s a)) * (n : ℝ) ^ X.card ≤
      (labelCell (ofAssignment (P.restrict X)) p).card := by
  have hglobal (p' : Profile I s a) :
      ((1 - σ) / Fintype.card (Profile I s a)) *
        (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber P p').card := by
    calc
      _ = (1 - σ) * ((Fintype.card (∀ i, V i) : ℝ) /
          Fintype.card (Profile I s a)) := by ring
      _ ≤ _ := (h.bounds p').1
  have hlocal := local_fiber_volume_of_fiber_volumes P X hglobal p
    (by simpa only [local_labelCell_eq_fiber] using hp)
  rw [LocalVertices.card_eq_pow hsize X, Nat.cast_pow] at hlocal
  simpa only [local_labelCell_eq_fiber] using hlocal

/-- A regular balanced prefix, including one obtained by editing earlier
labels, admits an actual next rank approximating prescribed regular colours.
The prefix is unchanged, the new rank has exact integer sizes, and all ranks
are approximately equitable. The output retains profile balance by paying
only the new rank's counting error; no old-rank counting budget is imposed. -/
theorem exists_balanced_rank_colour_approximation_bound
    (r c q : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (a : ℕ → ℕ) (δ : ℕ → ℝ) {σ σ' : ℝ} (hσ : σ < 1) (hr : 1 ≤ r) (hc : 0 < c)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1))
    (hbalanceBudget : σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile I (r + 1) a) ≤ σ') :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V r a, RegularCells P (fun _ => q) δ → BalancedProfiles P σ →
          ∀ f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c,
            (∀ e p, (relation P p e.val).Nonempty → ∀ i,
              RegularOn ((relation P p e.val).filter (fun x => f e x = i))
                (relation P p e.val) (FacePartition.FaceTest q e)
                (relativeDensity ((relation P p e.val).filter (fun x => f e x = i))
                  (relation P p e.val)) δsrc) →
            ∃ (Q : Labeling V (r + 1) a)
              (decode : ∀ e : Face (r + 1) I, Profile e.val r a → Fin (a (r + 1)) → Fin c),
              Q.truncate (Nat.le_succ r) = P ∧
              RegularCells Q (fun _ => q) δ ∧ ApproxEquitableCells Q δ ∧ BalancedProfiles Q σ' ∧
              (∀ e p j, ((relation P p e.val).filter (fun x => Q.topLabel e x = j)).card =
                equitableTarget (relation P p e.val).card (a (r + 1)) j) ∧
              (∀ e p, (((relation P p e.val).filter
                (fun x => f e x ≠ decode e (restrictProfile p e.val) (Q.topLabel e x))).card : ℝ) ≤
                  (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card) ∧
              (∀ e, ((changedLabels (f e) (fun x =>
                decode e (ofAssignment (P.restrict e.val) x) (Q.topLabel e x))).card : ℝ) ≤
                  (2 * c / a (r + 1) : ℝ) * Fintype.card (LocalVertices V e.val)) := by
  let : DecidableEq I := Classical.decEq I
  have haold : ∀ j ∈ Finset.Icc 2 r, 0 < a j := by
    intro j hj
    exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
  have hatop : 0 < a (r + 1) := ha (r + 1)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let ρ : ℝ := (1 - σ) / Fintype.card (Profile I r a)
  have hL : (0 : ℝ) < Fintype.card (Profile I r a) :=
    Nat.cast_pos.mpr (card_profile_pos I r a ha1 haold)
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hσ) hL
  obtain ⟨δsrc, hδsrc, N, hN, hsplit⟩ :=
    RandomSplit.exists_equitable_regular_fiber_colour_approximation_bound.{u, v, u}
      (r + 1) c (a (r + 1)) q I (by omega) hc hatop hρ hnew
  refine ⟨δsrc, hδsrc, N, hN, ?_⟩
  intro n hn V instV instNonempty hsize P hreg hbalance f hsource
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
      have h := hbalance.local_labelCell_volume_pow hsize e.val p hp
      simpa only [ρ, e.property] using h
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
      hsplit n hn V (fun i => (hsize i).le) e (Profile e.val r a)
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
  choose L decode hLsize hLreg hLedit using hlocal
  have hQreg : RegularCells (P.extend L) (fun _ => q) δ :=
    RegularCells.extend P L (fun _ => q) δ hreg (fun p e j hp => hLreg e p hp j)
  have hδall : ∀ j ∈ Finset.Icc 2 (r + 1), 0 ≤ δ j := by
    intro j hj
    by_cases hjr : j ≤ r
    · exact hδ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hjr⟩)
    · have hjtop : j = r + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
      simpa only [hjtop] using hnew.le
  have hQbalance : BalancedProfiles (P.extend L) σ' :=
    balancedProfiles_succ_of_regularCells (P.extend L) (fun _ => q) δ hr hatop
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
