module

public import SingletonTransfer.Regularity.PairHostRankThreeExtension
public import SingletonTransfer.Regularity.HierarchyBalanceIteration

/-!
# Full rank-three completion at arbitrary final balance schedules

Smaller internal pair errors recover any requested positive pair-profile
balance directly from actual regularity. A separate internal triple error
pays the remaining balance budget. Thus the fixed half-balanced source
iteration can feed a full hierarchy with any prescribed positive final
balance below one, with all errors and tests depending on the actual
pair alphabet and index count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition VertexRefinement FacePartition PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

namespace ComplexPartition

/-- The pair counting charge is at most half of the requested final balance. -/
def rankThreePairError (M t : ℕ) (η σ : ℝ) : ℝ :=
  min η (σ / (2 * (rankTwoCountingWeight M t + 1)))

theorem rankThreePairError_pos (M t : ℕ) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    0 < rankThreePairError M t η σ := by
  unfold rankThreePairError
  apply lt_min hη
  exact div_pos hσ (mul_pos (by norm_num) (by
    have := rankTwoCountingWeight_nonneg M t
    linarith))

theorem rankThreePairError_le (M t : ℕ) (η σ : ℝ) :
    rankThreePairError M t η σ ≤ η := min_le_left _ _

theorem rankThreePairError_budget (M t : ℕ) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    rankTwoCountingWeight M t * rankThreePairError M t η σ ≤ σ / 2 := by
  have hW := rankTwoCountingWeight_nonneg M t
  have hden : 0 < 2 * (rankTwoCountingWeight M t + 1) := by positivity
  have hbound : rankThreePairError M t η σ *
      (2 * (rankTwoCountingWeight M t + 1)) ≤ σ :=
    (le_div_iff₀ hden).mp (min_le_right η _)
  have hpos := rankThreePairError_pos M t hη hσ
  nlinarith only [hbound, hpos.le]

/-- The new triple counting charge is at most half of the final balance. -/
def rankThreeTopError (M₂ M₃ t : ℕ) (γ σ : ℝ) : ℝ :=
  min γ (σ / (2 * ((t.choose 3 : ℝ) *
    Nat.card (Profile (Fin t) 3 (rankThreeAlphabet M₂ M₃)) + 1)))

theorem rankThreeTopError_pos (M₂ M₃ t : ℕ) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    0 < rankThreeTopError M₂ M₃ t γ σ := by
  unfold rankThreeTopError
  apply lt_min hγ
  positivity

theorem rankThreeTopError_le (M₂ M₃ t : ℕ) (γ σ : ℝ) :
    rankThreeTopError M₂ M₃ t γ σ ≤ γ := min_le_left _ _

theorem rankThreeTopError_budget (M₂ M₃ t : ℕ) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    σ / 2 + (t.choose 3 : ℝ) * rankThreeTopError M₂ M₃ t γ σ *
      Nat.card (Profile (Fin t) 3 (rankThreeAlphabet M₂ M₃)) ≤ σ := by
  let A : ℝ := (t.choose 3 : ℝ) *
    Nat.card (Profile (Fin t) 3 (rankThreeAlphabet M₂ M₃))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hden : 0 < 2 * (A + 1) := by positivity
  have hbound : rankThreeTopError M₂ M₃ t γ σ * (2 * (A + 1)) ≤ σ :=
    (le_div_iff₀ hden).mp (min_le_right γ _)
  have hpos := rankThreeTopError_pos M₂ M₃ t hγ hσ
  have hb : σ / 2 + A * rankThreeTopError M₂ M₃ t γ σ ≤ σ := by
    nlinarith only [hbound, hpos.le]
  convert hb using 1
  dsimp only [A]
  ring

end ComplexPartition

namespace PairHostGeometry

variable {Host : Type v} [Fintype Host] [DecidableEq Host]

omit [Fintype Host] [DecidableEq Host] in
/-- Actual pair regularity pays a stronger profile-balance request. This
uses the genuine rank-one truncation and counts just the pair constraints. -/
theorem Good.tighten_balance {S : PairHostGeometry.{u, v} Host} {q : ℕ} {η β σ : ℝ}
    (h : S.Good q η σ) (hq : 0 < q) (hη : 0 ≤ η)
    (hbudget : rankTwoCountingWeight S.alphabet (Fintype.card S.Index) * η ≤ β) :
    S.Good q η β := by
  have hbalance : BalancedProfiles S.hierarchy
      (rankTwoCountingWeight S.alphabet (Fintype.card S.Index) * η) := by
    apply balancedProfiles_succ_of_regularCells S.hierarchy (fun _ => q) (fun _ => η)
      (r := 1) le_rfl (by change 0 < S.alphabet; exact S.alphabet_pos)
      (fun _ _ => hq) hη h.1 (σ := 0)
    · exact balancedProfiles_rankOne _ (rankTwoAlphabet_one _)
    · rw [zero_add, card_profile_rankTwo S.Index _ (rankTwoAlphabet_one _), Nat.cast_pow,
        rankTwoAlphabet_two]
      dsimp only [rankTwoCountingWeight]
      ring_nf
      exact le_rfl
  exact ⟨h.1, h.2.1, h.2.2.1, hbalance.mono_error hbudget, h.2.2.2.2⟩

/-- Enlarging requested errors or the total edit budget retains exactly
the same actual completed hierarchy, decoder and original-host source. -/
theorem RankThreeApproximation.mono
    {S : PairHostGeometry.{u, v} Host} {c M₃ q : ℕ} {H : Finset Host → Fin c}
    {η γ σ ν η' γ' σ' ν' : ℝ}
    (h : S.RankThreeApproximation H M₃ q η γ σ ν)
    (hη : η ≤ η') (hγ : γ ≤ γ') (hσ : σ ≤ σ') (hν : ν ≤ ν') :
    S.RankThreeApproximation H M₃ q η' γ' σ' ν' := by
  obtain ⟨R, decode, H', htrunc, hreg, heq, happ, hbalance, hfull, hdecode, hout, hedit⟩ := h
  have herr : ∀ j ∈ Finset.Icc 2 3, rankThreeError η γ j ≤ rankThreeError η' γ' j := by
    intro j _
    unfold rankThreeError
    split <;> assumption
  exact ⟨R, decode, H', htrunc, hreg.mono_error herr, heq, happ.mono_error herr,
    hbalance.mono_error hσ, hfull, hdecode, hout, hedit.trans hν⟩

/-- A full rank-three completion can meet arbitrary positive requested
pair/triple errors, arbitrary positive tests, and any final balance in
(0,1), all evaluated on the actual pair alphabet and class count. -/
theorem exists_balanced_rankThree_completion_schedules
    (c M₃ : ℕ) (hc : 0 < c) (hM₃ : 0 < M₃)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t)
    (η γ σ : ℕ → ℕ → ℝ) (hη : ∀ M t, 0 < η M t)
    (hγ : ∀ M t, 0 < γ M t) (hσ : ∀ M t, 0 < σ M t ∧ σ M t < 1) :
    ∃ ε : ℕ → ℕ → ℝ, (∀ M t, 0 < ε M t ∧ ε M t ≤ η M t) ∧
      ∃ δsrc : ℕ → ℕ → ℝ, (∀ M t, 0 < δsrc M t) ∧
        ∃ K : ℕ → ℕ → ℕ, (∀ M t, 0 < K M t) ∧
          ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
            (S : PairHostGeometry.{u, v} Host),
            K S.alphabet (Fintype.card S.Index) ≤ S.order →
            S.Good (q S.alphabet (Fintype.card S.Index))
              (ε S.alphabet (Fintype.card S.Index)) (1 / 2) →
            ∀ (H : Finset Host → Fin c) {ν : ℝ}, 0 ≤ ν →
            S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
              (δsrc S.alphabet (Fintype.card S.Index)) ν →
            S.RankThreeApproximation H M₃ (q S.alphabet (Fintype.card S.Index))
              (η S.alphabet (Fintype.card S.Index))
              (γ S.alphabet (Fintype.card S.Index))
              (σ S.alphabet (Fintype.card S.Index)) (ν + 2 * c / M₃) := by
  classical
  let ε : ℕ → ℕ → ℝ := fun M t => rankThreePairError M t (η M t) (σ M t)
  have hε (M t : ℕ) : 0 < ε M t ∧ ε M t ≤ η M t :=
    ⟨rankThreePairError_pos M t (hη M t) (hσ M t).1,
      rankThreePairError_le M t (η M t) (σ M t)⟩
  have hparams (M t : ℕ) := exists_rankThree_completion_bound.{u, v}
    c (max 1 M) M₃ (q (max 1 M) t) t hc
    (lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)) hM₃
    (hq (max 1 M) t) (hε (max 1 M) t).1.le
    (rankThreeTopError_pos (max 1 M) M₃ t (hγ (max 1 M) t) (hσ (max 1 M) t).1)
    (show σ (max 1 M) t / 2 < 1 by have := (hσ (max 1 M) t).2; linarith)
    (hσ (max 1 M) t).2
    (rankThreeTopError_budget (max 1 M) M₃ t (hγ (max 1 M) t) (hσ (max 1 M) t).1)
  choose δsrc hδsrc K hK hconstruct using hparams
  refine ⟨ε, hε, δsrc, hδsrc, K, hK, ?_⟩
  intro Host instBalancedScheduleHost instBalancedScheduleHostDecEq S horder hgood H ν hν hs
  have hM : max 1 S.alphabet = S.alphabet := max_eq_right S.alphabet_pos
  have hstrong : S.Good (q S.alphabet (Fintype.card S.Index))
      (ε S.alphabet (Fintype.card S.Index)) (σ S.alphabet (Fintype.card S.Index) / 2) :=
    hgood.tighten_balance (hq _ _) (hε _ _).1.le
      (rankThreePairError_budget _ _ (hη _ _) (hσ _ _).1)
  have h := hconstruct S.alphabet (Fintype.card S.Index) Host S hM.symm rfl horder
  have hcompletion : S.RankThreeApproximation H M₃ (q S.alphabet (Fintype.card S.Index))
      (ε S.alphabet (Fintype.card S.Index))
      (rankThreeTopError S.alphabet M₃ (Fintype.card S.Index)
        (γ S.alphabet (Fintype.card S.Index)) (σ S.alphabet (Fintype.card S.Index)))
      (σ S.alphabet (Fintype.card S.Index)) (ν + 2 * c / M₃) := by
    simpa only [hM] using h (by simpa only [hM] using hstrong) H hν
      (by simpa only [hM] using hs)
  exact hcompletion.mono (hε _ _).2 (rankThreeTopError_le _ _ _ _ _) le_rfl le_rfl

end PairHostGeometry

end SingletonTransfer.Regularity
