module

public import SingletonTransfer.Regularity.RankTwoColourApproximation
public import SingletonTransfer.Regularity.HierarchyBudgets

/-!
# Pair approximation at errors chosen from the actual class count

The pair alphabet is fixed before arbitrary regularity and balance error
schedules. A smaller construction error pays the actual global profile
count, while the source tolerance is still chosen before the test schedule.
The final class-size cutoff is numerical and applies to any actual finite
ordered index type of that cardinality.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

universe u v

attribute [local instance] Classical.propDecidable

local instance scheduledRankTwoIndexDecEq (I : Type u) : DecidableEq I :=
  Classical.decEq I

/-- One unary label and the prescribed number of pair labels. -/
def rankTwoAlphabet (M j : ℕ) : ℕ := if j = 2 then M else 1

@[simp] theorem rankTwoAlphabet_one (M : ℕ) : rankTwoAlphabet M 1 = 1 := by
  simp [rankTwoAlphabet]

@[simp] theorem rankTwoAlphabet_two (M : ℕ) : rankTwoAlphabet M 2 = M := by
  simp [rankTwoAlphabet]

/-- The coefficient of the pair-regularity error in full-profile counting. -/
def rankTwoCountingWeight (M t : ℕ) : ℝ :=
  (t.choose 2 : ℝ) * (M : ℝ) ^ t.choose 2

theorem rankTwoCountingWeight_nonneg (M t : ℕ) :
    0 ≤ rankTwoCountingWeight M t := by
  unfold rankTwoCountingWeight
  positivity

/-- Errors indexed by the actual child count can be prescribed after the
alphabet. The source tolerance precedes every test schedule; only the
class-size cutoff needs that schedule. -/
theorem exists_rankTwo_source_schedule_before_tests
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (η σ : ℕ → ℝ) (hη : ∀ t, 0 < η t) (hσ : ∀ t, 0 < σ t) :
    ∃ ε : ℕ → ℝ, (∀ t, 0 < ε t) ∧
      ∀ q : ℕ → ℕ, (∀ t, 0 < q t) →
        ∃ order : ℕ → ℕ, (∀ t, 0 < order t) ∧
          ∀ (I : Type u) [Fintype I] [LinearOrder I],
            ∀ n : ℕ, order (Fintype.card I) ≤ n →
              ∀ (V : I → Type v) [∀ i, Fintype (V i)],
                (∀ i, Fintype.card (V i) = n) →
                ∀ f : ∀ e : Face 2 I, LocalVertices V e.val → Fin c,
                  (∀ e j, RegularOn (labelCell (f e) j) Finset.univ
                    (FacePartition.FaceTest (q (Fintype.card I)) e)
                    (relativeDensity (labelCell (f e) j) Finset.univ)
                    (ε (Fintype.card I))) →
                  ∃ (Q : Labeling V 2 (rankTwoAlphabet M))
                    (decode : ∀ _e : Face 2 I, Fin M → Fin c),
                    Q.truncate (by omega : 1 ≤ 2) =
                      Labeling.rankOne V (rankTwoAlphabet_one M) ∧
                    RegularCells Q (fun _ => q (Fintype.card I))
                      (fun _ => η (Fintype.card I)) ∧
                    EquitableCells Q ∧
                    ApproxEquitableCells Q (fun _ => η (Fintype.card I)) ∧
                    BalancedProfiles Q (σ (Fintype.card I)) ∧
                    (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                    (∀ e, ((changedLabels (f e) (decode e ∘ Q.topLabel e)).card : ℝ) ≤
                      (2 * c / M : ℝ) * (n : ℝ) ^ 2) := by
  let γ : ℕ → ℝ := fun t =>
    min (η t) (σ t / (rankTwoCountingWeight M t + 1))
  have hγ (t : ℕ) : 0 < γ t :=
    lt_min (hη t) (div_pos (hσ t) (by
      have := rankTwoCountingWeight_nonneg M t
      linarith))
  have hγη (t : ℕ) : γ t ≤ η t := min_le_left _ _
  have hbudget (t : ℕ) : rankTwoCountingWeight M t * γ t ≤ σ t := by
    have hW := rankTwoCountingWeight_nonneg M t
    have hden : 0 < rankTwoCountingWeight M t + 1 := by linarith
    have hle : γ t ≤ σ t / (rankTwoCountingWeight M t + 1) := min_le_right _ _
    have hmul := (le_div_iff₀ hden).mp hle
    have hpos := (hγ t).le
    nlinarith only [hmul, hpos]
  have hper (t : ℕ) :=
    exists_rankTwo_colour_approximation_before_index_tests.{u, v}
      c (rankTwoAlphabet M) hc (rankTwoAlphabet_one M)
      (by simpa only [rankTwoAlphabet_two] using hM) (hγ t)
  choose ε hε hsplit using hper
  refine ⟨ε, hε, ?_⟩
  intro q hq
  have horders (t : ℕ) := hsplit t (q t) t (hq t)
  choose order horder hbuild using horders
  refine ⟨order, horder, ?_⟩
  intro I instI instOrder n hn V instV hsize f hsource
  let : DecidableEq I := Classical.decEq I
  obtain ⟨Q, decode, htrunc, hreg, heq, happ, hbalance, hne, hedit⟩ :=
    hbuild (Fintype.card I) I le_rfl n hn V hsize f hsource
  have hbalance' : BalancedProfiles Q (σ (Fintype.card I)) := by
    apply hbalance.mono_error
    simpa only [rankTwoAlphabet_two, rankTwoCountingWeight, mul_assoc,
      mul_left_comm, mul_comm] using hbudget (Fintype.card I)
  refine ⟨Q, decode, htrunc,
    hreg.mono_error (fun _ _ => hγη (Fintype.card I)), heq,
    happ.mono_error (fun _ _ => hγη (Fintype.card I)), hbalance', hne, ?_⟩
  intro e
  convert hedit e using 1
  · apply congrArg (fun S : Finset (LocalVertices V e.val) => (S.card : ℝ))
    ext x
    simp only [mem_changedLabels, Function.comp_apply]
    rfl
  · rw [rankTwoAlphabet_two]

end SingletonTransfer.Regularity.ComplexPartition
