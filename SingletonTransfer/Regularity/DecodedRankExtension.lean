module

public import SingletonTransfer.Regularity.DecodedBoundaryRegularity
public import SingletonTransfer.Regularity.BalancedRankApproximation

/-!
# An actual next rank after decoding the lower hierarchy

The source colours may be regular on a different old hierarchy. Compatible
face decoders and the explicit fine-volume budget transfer that regularity
to the actual balanced prefix used by the next-rank construction. One and
the same output hierarchy then has regular cells, approximate equitability,
profile balance, exact integer sizes at the new rank, and the stated colour
approximation bound.

The final-prefix alphabet is fixed before the source and edit tolerances.
This order is essential: the fine-volume factor still depends on that
alphabet. These one-step results do not assert a self-consistent choice of
the alphabet and the complexity of the earlier host regularization.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- Global profile balance supplies the volume of every actual local
relation, without a new counting budget or equal vertex-class sizes. -/
theorem BalancedProfiles.relation_volume
    {I : Type u} [Fintype I] {V : I → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {s : ℕ} {a : ℕ → ℕ}
    {P : Labeling V s a} {σ : ℝ} (h : BalancedProfiles P σ)
    (p : Profile I s a) (X : Finset I) :
    ((1 - σ) / Fintype.card (Profile I s a)) *
      (Fintype.card (LocalVertices V X) : ℝ) ≤ (relation P p X).card := by
  apply relation_volume_of_fiber_volume P p X
  calc
    _ = (1 - σ) * ((Fintype.card (∀ i, V i) : ℝ) /
        Fintype.card (Profile I s a)) := by ring
    _ ≤ _ := (h.bounds p).1

/-- A fixed balanced prefix can be extended using colours regular on a
different old alphabet. The actual fine-boundary volume is supplied by
balance, and the necessary slicing budget remains explicit. -/
theorem exists_decoded_balanced_rank_extension_bound
    (r c q : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (b : ℕ → ℕ) (δ : ℕ → ℝ) {σ σ' : ℝ} (hσ : σ < 1)
    (hr : 1 ≤ r) (hc : 0 < c) (hb1 : b 1 = 1)
    (hb : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < b j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1))
    (hbalanceBudget : σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile I (r + 1) b) ≤ σ') :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ (a : ℕ → ℕ) (P : Labeling V r a) (Q : Labeling V r b)
          (D : ∀ Y : ↥(completeFaces (I := I) r),
            Profile Y.val r b → Fin (a Y.val.card))
          (η : ↥(completeFaces (I := I) r) → ℝ) (δold : ℝ),
          0 ≤ δold → RegularCells Q (fun _ => q) δ → BalancedProfiles Q σ →
          (∀ Y, ((changedLabels (P.label Y)
            (fun x => D Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
              η Y * Fintype.card (LocalVertices V Y.val)) →
          (∀ e : Face (r + 1) I,
            2 * (δold + lowerLabelEditSum η e.val) ≤
              ((1 - σ) / Fintype.card (Profile I r b)) * ε ^ 2) →
          ∀ f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c,
            (∀ e p i,
              RegularOn ((relation P p e.val).filter (fun x => f e x = i))
                (relation P p e.val) (FacePartition.FaceTest q e)
                (relativeDensity ((relation P p e.val).filter (fun x => f e x = i))
                  (relation P p e.val)) δold) →
            ∃ (R : Labeling V (r + 1) b)
              (decode : ∀ e : Face (r + 1) I,
                Profile e.val r b → Fin (b (r + 1)) → Fin c),
              R.truncate (Nat.le_succ r) = Q ∧
              RegularCells R (fun _ => q) δ ∧ ApproxEquitableCells R δ ∧
              BalancedProfiles R σ' ∧
              (∀ e p j, ((relation Q p e.val).filter (fun x => R.topLabel e x = j)).card =
                equitableTarget (relation Q p e.val).card (b (r + 1)) j) ∧
              (∀ e p, (((relation Q p e.val).filter
                (fun x => f e x ≠ decode e (restrictProfile p e.val) (R.topLabel e x))).card : ℝ) ≤
                  (2 * c / b (r + 1) : ℝ) * (relation Q p e.val).card) ∧
              (∀ e, ((changedLabels (f e) (fun x =>
                decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                  (2 * c / b (r + 1) : ℝ) * Fintype.card (LocalVertices V e.val)) := by
  obtain ⟨ε, hε, N, hN, hstep⟩ := exists_balanced_rank_colour_approximation_bound.{u, v}
    r c q I b δ hσ hr hc hb1 hb hq hδ hnew hbalanceBudget
  refine ⟨ε, hε, N, hN, ?_⟩
  intro n hn V instV instNonempty hsize a P Q D η δold hδold hreg hbalance hedit hbudget f hsource
  have hbold : ∀ j ∈ Finset.Icc 2 r, 0 < b j := by
    intro j hj
    exact hb j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
  have hρ : 0 < (1 - σ) / Fintype.card (Profile I r b) :=
    div_pos (sub_pos.mpr hσ) (Nat.cast_pos.mpr (card_profile_pos I r b hb1 hbold))
  apply hstep n hn V hsize Q hreg hbalance f
  intro e p _ i
  exact regularOn_colour_on_decoded_relation P Q D p e (by omega) (by omega)
    (f e) (f e) i q hq η hedit (hsource e (decodeProfile D p) i)
    hδold hε hρ (hbalance.relation_volume p e.val)
    (μ := 0) (by simp) (by simpa only [add_zero] using hbudget e)

/-- With the final-prefix alphabet fixed, one positive tolerance suffices
both for the old source colours and for each actual lower-face decoding
error. It is chosen before the old alphabet, all labels, and all vertex data. -/
theorem exists_uniform_decoded_rank_extension_bound
    (r c q : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (b : ℕ → ℕ) (δ : ℕ → ℝ) {σ σ' : ℝ} (hσ : σ < 1)
    (hr : 1 ≤ r) (hc : 0 < c) (hb1 : b 1 = 1)
    (hb : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < b j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1))
    (hbalanceBudget : σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile I (r + 1) b) ≤ σ') :
    ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ (a : ℕ → ℕ) (P : Labeling V r a) (Q : Labeling V r b)
          (D : ∀ Y : ↥(completeFaces (I := I) r),
            Profile Y.val r b → Fin (a Y.val.card)),
          RegularCells Q (fun _ => q) δ → BalancedProfiles Q σ →
          (∀ Y, ((changedLabels (P.label Y)
            (fun x => D Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
              τ * Fintype.card (LocalVertices V Y.val)) →
          ∀ f : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin c,
            (∀ e p i,
              RegularOn ((relation P p e.val).filter (fun x => f e x = i))
                (relation P p e.val) (FacePartition.FaceTest q e)
                (relativeDensity ((relation P p e.val).filter (fun x => f e x = i))
                  (relation P p e.val)) τ) →
            ∃ (R : Labeling V (r + 1) b)
              (decode : ∀ e : Face (r + 1) I,
                Profile e.val r b → Fin (b (r + 1)) → Fin c),
              R.truncate (Nat.le_succ r) = Q ∧
              RegularCells R (fun _ => q) δ ∧ ApproxEquitableCells R δ ∧
              BalancedProfiles R σ' ∧
              (∀ e p j, ((relation Q p e.val).filter (fun x => R.topLabel e x = j)).card =
                equitableTarget (relation Q p e.val).card (b (r + 1)) j) ∧
              (∀ e p, (((relation Q p e.val).filter
                (fun x => f e x ≠ decode e (restrictProfile p e.val) (R.topLabel e x))).card : ℝ) ≤
                  (2 * c / b (r + 1) : ℝ) * (relation Q p e.val).card) ∧
              (∀ e, ((changedLabels (f e) (fun x =>
                decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                  (2 * c / b (r + 1) : ℝ) * Fintype.card (LocalVertices V e.val)) := by
  obtain ⟨ε, hε, N, hN, hstep⟩ := exists_decoded_balanced_rank_extension_bound.{u, v}
    r c q I b δ hσ hr hc hb1 hb hq hδ hnew hbalanceBudget
  let C : ℝ := Fintype.card ↥(completeFaces (I := I) r)
  let ρ : ℝ := (1 - σ) / Fintype.card (Profile I r b)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hbold : ∀ j ∈ Finset.Icc 2 r, 0 < b j := by
    intro j hj
    exact hb j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
  have hρ : 0 < ρ :=
    div_pos (sub_pos.mpr hσ) (Nat.cast_pos.mpr (card_profile_pos I r b hb1 hbold))
  let τ : ℝ := ρ * ε ^ 2 / (2 * (C + 1))
  have hden : 0 < 2 * (C + 1) := by positivity
  have hτ : 0 < τ := div_pos (mul_pos hρ (sq_pos_of_pos hε)) hden
  have hscale : 2 * (τ + C * τ) = ρ * ε ^ 2 := by
    dsimp only [τ]
    field_simp
    ring
  have hbudget (e : Face (r + 1) I) :
      2 * (τ + lowerLabelEditSum (fun _ : ↥(completeFaces (I := I) r) => τ) e.val) ≤
        ρ * ε ^ 2 := by
    have hsum : lowerLabelEditSum (fun _ : ↥(completeFaces (I := I) r) => τ) e.val ≤
        C * τ := by
      dsimp only [lowerLabelEditSum]
      calc
        _ ≤ ∑ _Y : ↥(completeFaces (I := I) r), τ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => hτ.le)
        _ = C * τ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
    linarith
  refine ⟨τ, hτ, N, hN, ?_⟩
  intro n hn V instV instNonempty hsize a P Q D hreg hbalance hedit f hsource
  exact hstep n hn V hsize a P Q D (fun _ => τ) τ hτ.le hreg hbalance hedit
    hbudget f hsource

end SingletonTransfer.Regularity.ComplexPartition
