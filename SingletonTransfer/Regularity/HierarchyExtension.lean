module

public import SingletonTransfer.Regularity.RankExtensionExistence

/-!
# Extending an arbitrary admissible lower-rank hierarchy

Uniform one-rank extensions can be iterated while retaining every initially
given lower label exactly. The same class-order cutoff works for every
initial hierarchy satisfying the stated regularity and equitability. The
explicit prefix counting budgets provide the boundary volumes needed at
each step; no strengthening of the initial regularity is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- The threshold precedes both the vertex classes and the arbitrary
admissible initial lower-rank hierarchy. All initially given labels survive
as an exact truncation of the output hierarchy. -/
theorem exists_hierarchy_extension_with_prefix_budgets
    (I : Type u) [Fintype I] [LinearOrder I]
    (r s : ℕ) (a : ℕ → ℕ) (q : ℕ) (δ : ℕ → ℝ)
    (hr : 1 ≤ r) (hrs : r ≤ s) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) (hq : 0 < q)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 < δ j)
    (hbudget : ∀ t : ℕ, t ≤ s →
      (∑ j ∈ Finset.Icc 2 t, ((Fintype.card I).choose j : ℝ) * δ j) ≤
        (1 / 2 : ℝ) / Fintype.card (Profile I t a)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V r a, RegularCells P (fun _ => q) δ → EquitableCells P →
          ∃ Q : Labeling V s a,
            Q.truncate hrs = P ∧ RegularCells Q (fun _ => q) δ ∧ EquitableCells Q := by
  revert ha hδ hbudget
  induction s, hrs using Nat.le_induction with
  | base =>
    intro _ha _hδ _hbudget
    refine ⟨0, ?_⟩
    intro n _hn V _ _ _hsize P hPreg hPeq
    exact ⟨P, P.truncate_refl, hPreg, hPeq⟩
  | succ t hrt ih =>
    intro ha hδ hbudget
    have ht : 1 ≤ t := hr.trans hrt
    have haold : ∀ j ∈ Finset.Icc 2 t, 0 < a j := by
      intro j hj
      exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ t)⟩)
    have hδold : ∀ j ∈ Finset.Icc 2 t, 0 < δ j := by
      intro j hj
      exact hδ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ t)⟩)
    obtain ⟨N0, hN0⟩ := ih haold hδold
      (fun k hk => hbudget k (hk.trans (Nat.le_succ t)))
    obtain ⟨N1, hN1⟩ := exists_regular_equitable_rank_extension_bound
      t q I a δ ht ha1 ha hq (fun j hj => (hδold j hj).le)
      (hδ (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    refine ⟨max N0 N1, ?_⟩
    intro n hn V _ _ hsize P hPreg hPeq
    obtain ⟨R, hRP, hRreg, hReq⟩ := hN0 n ((le_max_left _ _).trans hn)
      V hsize P hPreg hPeq
    obtain ⟨Q, hQR, hQreg, hQeq⟩ := hN1 n ((le_max_right _ _).trans hn)
      V hsize R hRreg hReq (hbudget t (Nat.le_succ t))
    refine ⟨Q, ?_, hQreg, hQeq⟩
    calc
      Q.truncate (hrt.trans (Nat.le_succ t)) =
          (Q.truncate (Nat.le_succ t)).truncate hrt :=
        (Q.truncate_trans (Nat.le_succ t) hrt).symm
      _ = R.truncate hrt := congrArg (fun T => T.truncate hrt) hQR
      _ = P := hRP

/-- The explicit final counting budget also realizes every output profile
with uniform volume bounds, while preserving the prescribed initial ranks. -/
theorem exists_balanced_hierarchy_extension_bound
    (I : Type u) [Fintype I] [LinearOrder I]
    (r s : ℕ) (a : ℕ → ℕ) (q : ℕ) (δ : ℕ → ℝ)
    (hr : 1 ≤ r) (hrs : r ≤ s) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) (hq : 0 < q)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 < δ j)
    (hbudget : ∀ t : ℕ, t ≤ s →
      (∑ j ∈ Finset.Icc 2 t, ((Fintype.card I).choose j : ℝ) * δ j) ≤
        (1 / 2 : ℝ) / Fintype.card (Profile I t a)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V r a, RegularCells P (fun _ => q) δ → EquitableCells P →
          ∃ Q : Labeling V s a,
            Q.truncate hrs = P ∧ RegularCells Q (fun _ => q) δ ∧ EquitableCells Q ∧
            (∀ p : Profile I s a,
              (1 / 2 : ℝ) * ((Fintype.card (∀ i, V i) : ℝ) /
                  Fintype.card (Profile I s a)) ≤ (fiber Q p).card ∧
              ((fiber Q p).card : ℝ) ≤ (3 / 2 : ℝ) *
                ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) ∧
              (fiber Q p).Nonempty) := by
  obtain ⟨N, hN⟩ := exists_hierarchy_extension_with_prefix_budgets
    I r s a q δ hr hrs ha1 ha hq hδ hbudget
  refine ⟨N, ?_⟩
  intro n hn V _ _ hsize P hPreg hPeq
  obtain ⟨Q, hQP, hQreg, hQeq⟩ := hN n hn V hsize P hPreg hPeq
  refine ⟨Q, hQP, hQreg, hQeq, ?_⟩
  intro p
  have hb := card_fiber_relative_bounds_of_regularCells Q (fun _ => q) δ ha1 ha
    (fun _ _ _ => hq) (fun j hj => (hδ j hj).le) hQreg
    (σ := 1 / 2) (by norm_num) (hbudget s le_rfl) p
  have hp := fiber_nonempty_of_regularCells Q (fun _ => q) δ ha1 ha
    (fun _ _ _ => hq) (fun j hj => (hδ j hj).le) hQreg
    (σ := 1 / 2) (by norm_num) (hbudget s le_rfl) p
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hb
  exact ⟨hb.1, hb.2, hp⟩

end SingletonTransfer.Regularity.ComplexPartition
