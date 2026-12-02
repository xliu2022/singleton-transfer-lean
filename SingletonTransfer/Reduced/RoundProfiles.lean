module

public import SingletonTransfer.Hypergraph.Faces

/-!
# Profiles for successive sampling rounds

Zero denotes an unsampled class.  Positive labels denote sampling rounds
and may occur only once in an admissible profile.
-/

@[expose] public section

namespace SingletonTransfer.Reduced.Rounds

/-- Every label is at most `j`, and each positive label occurs at most once. -/
def Admissible {k : ℕ} (j : ℕ) (ν : Fin k → ℕ) : Prop :=
  (∀ i, ν i ≤ j) ∧ ∀ i l, ν i ≠ 0 → ν l = ν i → l = i

/-- The number of coordinates which have already been sampled. -/
def positiveCount {k : ℕ} (ν : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter fun i => ν i ≠ 0).card

/-- A profile with no available positive round consists entirely of zeros. -/
theorem admissible_zero_iff {k : ℕ} (ν : Fin k → ℕ) :
    Admissible 0 ν ↔ ν = 0 := by
  constructor
  · intro h
    funext i
    exact Nat.eq_zero_of_le_zero (h.1 i)
  · intro h
    subst ν
    exact ⟨fun _ => le_rfl, fun _ _ h => (h rfl).elim⟩

@[simp] theorem positiveCount_zero (k : ℕ) :
    positiveCount (0 : Fin k → ℕ) = 0 := by
  simp [positiveCount]

/-- A round-zero admissible profile has no positive coordinates. -/
theorem positiveCount_of_admissible_zero {k : ℕ} {ν : Fin k → ℕ}
    (h : Admissible 0 ν) : positiveCount ν = 0 := by
  rw [(admissible_zero_iff ν).mp h, positiveCount_zero]

/-- No profile has more positive coordinates than its total number of coordinates. -/
theorem positiveCount_le {k : ℕ} (ν : Fin k → ℕ) : positiveCount ν ≤ k := by
  simpa only [positiveCount, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => ν i ≠ 0))

/-- Erasing one positive label reduces the positive-coordinate count by one. -/
theorem positiveCount_update_zero {k : ℕ} (ν : Fin k → ℕ) (i : Fin k)
    (hi : ν i ≠ 0) :
    positiveCount ν = positiveCount (Function.update ν i 0) + 1 := by
  classical
  have hsets : (Finset.univ.filter fun l => ν l ≠ 0) =
      insert i (Finset.univ.filter fun l => Function.update ν i 0 l ≠ 0) := by
    ext l
    by_cases hli : l = i
    · subst l
      exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        (Finset.mem_insert_self _ _)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        hli, false_or, Function.update_of_ne hli]
  have hnot : i ∉ (Finset.univ.filter fun l => Function.update ν i 0 l ≠ 0) := by
    simp
  unfold positiveCount
  rw [hsets, Finset.card_insert_of_notMem hnot]

/-- Removing the unique occurrence of the new round leaves an admissible
profile for the preceding round. -/
theorem admissible_update_zero {k j : ℕ} {ν : Fin k → ℕ}
    (h : Admissible (j + 1) ν) {i : Fin k} (hi : ν i = j + 1) :
    Admissible j (Function.update ν i 0) ∧
      positiveCount ν = positiveCount (Function.update ν i 0) + 1 ∧
      ∀ l, l ≠ i → ν l ≠ j + 1 := by
  have hνi : ν i ≠ 0 := by omega
  have hothers (l : Fin k) (hli : l ≠ i) : ν l ≠ j + 1 := by
    intro hl
    exact hli (h.2 i l hνi (hl.trans hi.symm))
  refine ⟨⟨?_, ?_⟩, positiveCount_update_zero ν i hνi, hothers⟩
  · intro l
    by_cases hli : l = i
    · subst l
      simp
    · rw [Function.update_of_ne hli]
      have hbound := h.1 l
      have hne := hothers l hli
      omega
  · intro l q hl hql
    have hli : l ≠ i := by
      intro hli
      subst l
      simp at hl
    have hqi : q ≠ i := by
      intro hqi
      subst q
      simp only [Function.update_self] at hql
      exact hl hql.symm
    rw [Function.update_of_ne hli] at hl
    rw [Function.update_of_ne hli, Function.update_of_ne hqi] at hql
    exact h.2 l q hl hql

/-- An admissible profile either already belongs to the preceding round,
or contains one new-round coordinate whose erasure gives such a profile. -/
theorem admissible_succ_cases {k j : ℕ} {ν : Fin k → ℕ}
    (h : Admissible (j + 1) ν) :
    Admissible j ν ∨ ∃ i : Fin k, ν i = j + 1 ∧
      Admissible j (Function.update ν i 0) ∧
        positiveCount ν = positiveCount (Function.update ν i 0) + 1 ∧
        ∀ l, l ≠ i → ν l ≠ j + 1 := by
  classical
  by_cases hj : ∀ i, ν i ≤ j
  · exact Or.inl ⟨hj, h.2⟩
  · push Not at hj
    obtain ⟨i, hi⟩ := hj
    have heq : ν i = j + 1 := by have := h.1 i; omega
    exact Or.inr ⟨i, heq, admissible_update_zero h heq⟩

/-- Distinct round labels yield an admissible entirely sampled profile. -/
theorem admissible_of_injective_rounds {k r : ℕ} (w : Fin k → Fin r)
    (hw : Function.Injective w) :
    Admissible r (fun i => (w i).val + 1) := by
  refine ⟨?_, ?_⟩
  · intro i
    change (w i).val + 1 ≤ r
    have := (w i).isLt
    omega
  · intro i l _ hli
    change (w l).val + 1 = (w i).val + 1 at hli
    apply hw
    apply Fin.ext
    exact Nat.add_right_cancel hli

/-- A positive label in every coordinate gives exactly `k` sampled coordinates. -/
theorem positiveCount_rounds {k r : ℕ} (w : Fin k → Fin r) :
    positiveCount (fun i => (w i).val + 1) = k := by
  simp [positiveCount]

/-- Both conclusions needed when averaging over injective tuples of rounds. -/
theorem admissible_and_count_of_injective_rounds {k r : ℕ} (w : Fin k → Fin r)
    (hw : Function.Injective w) :
    Admissible r (fun i => (w i).val + 1) ∧
      positiveCount (fun i => (w i).val + 1) = k :=
  ⟨admissible_of_injective_rounds w hw, positiveCount_rounds w⟩

end SingletonTransfer.Reduced.Rounds
