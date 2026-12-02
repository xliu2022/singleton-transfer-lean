module

public import SingletonTransfer.Regularity.RankHostHierarchyExtension
public import SingletonTransfer.Regularity.RankCompletionErrorBudget
public import SingletonTransfer.Regularity.HierarchyBalanceIteration

/-!
# Full finite-rank completion at arbitrary final vector error schedules

The internal errors recover any requested positive lower profile balance
directly from genuine regularity. The remaining new-rank charge fits in
the same numerical budget. Thus a half-balanced source iteration supplies
a full hierarchy at any prescribed positive final errors and balance,
evaluated on the actual lower alphabet vector and actual class count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition VertexRefinement FacePartition

universe u v

attribute [local instance] Classical.propDecidable

namespace ComplexPartition

/-- A positive unary-normalized alphabet for every numerical schedule input. -/
def positiveCompletionAlphabet (a : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 1 then 1 else max 1 (a j)

@[simp] theorem positiveCompletionAlphabet_one (a : ℕ → ℕ) :
    positiveCompletionAlphabet a 1 = 1 := by
  simp only [positiveCompletionAlphabet, ↓reduceIte]

theorem positiveCompletionAlphabet_pos (a : ℕ → ℕ) (j : ℕ) :
    0 < positiveCompletionAlphabet a j := by
  unfold positiveCompletionAlphabet
  split
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)

end ComplexPartition

namespace RankHostGeometry

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

omit [Fintype Host] [DecidableEq Host] in
theorem positiveCompletionAlphabet_eq (S : RankHostGeometry.{u, v} r Host) :
    positiveCompletionAlphabet S.alphabet = S.alphabet := by
  funext j
  unfold positiveCompletionAlphabet
  split
  next hj => simpa only [hj] using S.alphabet_one.symm
  next _ => exact max_eq_right (S.alphabet_pos_all j)

omit [Fintype Host] [DecidableEq Host] in
/-- Actual lower-rank regularity pays a stronger full profile balance,
using the entire genuine lower counting sum. -/
theorem Good.tighten_balance {S : RankHostGeometry.{u, v} r Host}
    {q : ℕ} {δ : ℕ → ℝ} {β σ : ℝ}
    (h : S.Good q δ σ) (hq : 0 < q)
    (hδ : ∀ j ∈ Finset.Icc 2 (r + 1), 0 ≤ δ j) (hβ : β < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 (r + 1), ((Fintype.card S.Index).choose j : ℝ) * δ j) *
      Nat.card (Profile (Fin (Fintype.card S.Index)) (r + 1) S.alphabet) ≤ β) :
    S.Good q δ β := by
  let instPrefixVertexNonempty : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  have hL : (0 : ℝ) < Fintype.card (Profile S.Index (r + 1) S.alphabet) :=
    Nat.cast_pos.mpr (card_profile_pos S.Index (r + 1) S.alphabet
      S.alphabet_one S.alphabet_pos)
  have hcount : (∑ j ∈ Finset.Icc 2 (r + 1), ((Fintype.card S.Index).choose j : ℝ) * δ j) ≤
      β / Fintype.card (Profile S.Index (r + 1) S.alphabet) := by
    apply (le_div_iff₀ hL).mpr
    simpa only [card_profile_eq_ordinal] using hbudget
  have hbalance := balancedProfiles_of_regularCells S.hierarchy (fun _ => q) δ
    S.alphabet_one S.alphabet_pos (fun _ _ _ => hq) hδ h.1 hβ hcount
  exact ⟨h.1, h.2.1, h.2.2.1, hbalance, h.2.2.2.2⟩

/-- One positive schedule of tighter rank errors, one source tolerance
schedule and one terminal order schedule complete every actual successful
geometry. All are functions of its full alphabet vector and class count. -/
theorem exists_balanced_rank_completion_schedules
    (r c M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ a t, 0 < q a t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ) (hδ : ∀ a t j, 0 < δ a t j)
    (σ : (ℕ → ℕ) → ℕ → ℝ) (hσ : ∀ a t, 0 < σ a t ∧ σ a t < 1) :
    ∃ ε : (ℕ → ℕ) → ℕ → ℕ → ℝ,
      (∀ a t j, 0 < ε a t j ∧ ε a t j ≤ δ a t j) ∧
      ∃ δsrc : (ℕ → ℕ) → ℕ → ℝ, (∀ a t, 0 < δsrc a t) ∧
        ∃ K : (ℕ → ℕ) → ℕ → ℕ, (∀ a t, 0 < K a t) ∧
          ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
            (S : RankHostGeometry.{u, v} r Host),
            K S.alphabet (Fintype.card S.Index) ≤ S.order →
            S.Good (q S.alphabet (Fintype.card S.Index))
              (ε S.alphabet (Fintype.card S.Index)) (1 / 2) →
            ∀ (H : Finset Host → Fin c) {ν : ℝ}, 0 ≤ ν →
            S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
              (δsrc S.alphabet (Fintype.card S.Index)) ν →
            S.RankApproximation H M (q S.alphabet (Fintype.card S.Index))
              (δ S.alphabet (Fintype.card S.Index))
              (σ S.alphabet (Fintype.card S.Index)) (ν + 2 * c / M) := by
  classical
  let ε : (ℕ → ℕ) → ℕ → ℕ → ℝ := fun a t =>
    rankCompletionError r a M t (δ a t) (σ a t)
  have hε (a : ℕ → ℕ) (t j : ℕ) : 0 < ε a t j ∧ ε a t j ≤ δ a t j :=
    ⟨rankCompletionError_pos r a M t (hδ a t j) (hσ a t).1,
      rankCompletionError_le r a M t (δ a t) (σ a t) j⟩
  have hparams (a : ℕ → ℕ) (t : ℕ) := exists_rank_completion_bound.{u, v}
    r c M (q (positiveCompletionAlphabet a) t) t (positiveCompletionAlphabet a)
    hc hM (hq _ _) (positiveCompletionAlphabet_one a)
    (fun j _ => positiveCompletionAlphabet_pos a j)
    (δ := ε (positiveCompletionAlphabet a) t)
    (fun j _ => (hε _ _ j).1.le) (hε _ _ (r + 2)).1
    (show σ (positiveCompletionAlphabet a) t / 2 < 1 by
      have := (hσ (positiveCompletionAlphabet a) t).2
      linarith)
    (hσ (positiveCompletionAlphabet a) t).2
    (rankCompletionError_top_budget r (positiveCompletionAlphabet a) M t
      (δ (positiveCompletionAlphabet a) t) (hσ (positiveCompletionAlphabet a) t).1)
  choose δsrc hδsrc K hK hconstruct using hparams
  refine ⟨ε, hε, δsrc, hδsrc, K, hK, ?_⟩
  intro Host instRankScheduleHost instRankScheduleHostDecEq S horder hgood H ν hν hs
  have ha := S.positiveCompletionAlphabet_eq
  have hstrong : S.Good (q S.alphabet (Fintype.card S.Index))
      (ε S.alphabet (Fintype.card S.Index)) (σ S.alphabet (Fintype.card S.Index) / 2) :=
    hgood.tighten_balance (hq _ _) (fun j _ => (hε _ _ j).1.le)
      (by have := (hσ S.alphabet (Fintype.card S.Index)).2; linarith)
      (rankCompletionError_prefix_budget r S.alphabet M (Fintype.card S.Index)
        (δ S.alphabet (Fintype.card S.Index)) (hσ _ _).1)
  have h := hconstruct S.alphabet (Fintype.card S.Index) Host S ha.symm rfl horder
  have hcompletion : S.RankApproximation H M (q S.alphabet (Fintype.card S.Index))
      (ε S.alphabet (Fintype.card S.Index))
      (σ S.alphabet (Fintype.card S.Index)) (ν + 2 * c / M) := by
    simpa only [ha] using h (by simpa only [ha] using hstrong) H hν
      (by simpa only [ha] using hs)
  exact hcompletion.mono (fun j _ => (hε _ _ j).2) le_rfl le_rfl

end RankHostGeometry

end SingletonTransfer.Regularity
