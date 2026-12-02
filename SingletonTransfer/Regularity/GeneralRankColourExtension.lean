module

public import SingletonTransfer.Regularity.BalancedRankApproximation

/-!
# Gluing actual local colour approximations into one hierarchy extension

All maps and decoders are actual functions on the same lower hierarchy.
Their local exact sizes, regularity and edit bounds are assembled without
changing the lower labels or introducing an additional error term.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- Actual local colour maps on all top faces glue to one compatible
extension, with the original balance budget and total edit estimate. -/
theorem exists_rank_extension_of_local_colour_approximations
    {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {r c q : ℕ} {a : ℕ → ℕ} {δ : ℕ → ℝ} {σ σ' : ℝ}
    (hr : 1 ≤ r) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1))
    (hbalanceBudget : σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile I (r + 1) a) ≤ σ')
    (P : Labeling V r a) (hreg : RegularCells P (fun _ => q) δ)
    (hbalance : BalancedProfiles P σ)
    (f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c)
    (hlocal : ∀ e : Face (r + 1) I,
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
            (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card)) :
    ∃ (Q : Labeling V (r + 1) a)
      (decode : ∀ e : Face (r + 1) I, Profile e.val r a → Fin (a (r + 1)) → Fin c),
      Q.truncate (Nat.le_succ r) = P ∧
      RegularCells Q (fun _ => q) δ ∧ ApproxEquitableCells Q δ ∧
      BalancedProfiles Q σ' ∧
      (∀ e p j, ((relation P p e.val).filter (fun x => Q.topLabel e x = j)).card =
        equitableTarget (relation P p e.val).card (a (r + 1)) j) ∧
      (∀ e p, (((relation P p e.val).filter
        (fun x => f e x ≠ decode e (restrictProfile p e.val) (Q.topLabel e x))).card : ℝ) ≤
          (2 * c / a (r + 1) : ℝ) * (relation P p e.val).card) ∧
      (∀ e, ((changedLabels (f e) (fun x =>
        decode e (ofAssignment (P.restrict e.val) x) (Q.topLabel e x))).card : ℝ) ≤
          (2 * c / a (r + 1) : ℝ) * Fintype.card (LocalVertices V e.val)) := by
  have hatop : 0 < a (r + 1) := ha (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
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
