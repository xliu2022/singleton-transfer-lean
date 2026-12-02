module

public import SingletonTransfer.Regularity.HierarchyBudgets
public import SingletonTransfer.Regularity.RankExtensionExistence

/-!
# Actual equitable hierarchies with prescribed finite parameters

The alphabets and error tolerances are chosen before the vertex classes.
Starting with the unary layer, successive rank extensions retain every old
label and split all actual boundaries equitably. Smaller internal errors
provide the counting budgets needed to continue the construction.

This construction prescribes the lower hierarchy. Regularizing a separate
host edge relation while retaining an arbitrary initial hierarchy is a
further requirement of the strengthened regularity theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- Prefix counting budgets permit successive actual rank extensions.
The order threshold is chosen before all equal-order nonempty clusters. -/
theorem exists_hierarchy_with_prefix_budgets (I : Type u) [Fintype I] [LinearOrder I]
    (a : ℕ → ℕ) (q : ℕ) (δ : ℕ → ℝ) (ha1 : a 1 = 1) (hq : 0 < q) :
    ∀ s : ℕ,
      (∀ j ∈ Finset.Icc 2 s, 0 < a j) →
      (∀ j ∈ Finset.Icc 2 s, 0 < δ j) →
      (∀ r : ℕ, r ≤ s →
        (∑ j ∈ Finset.Icc 2 r, ((Fintype.card I).choose j : ℝ) * δ j) ≤
          (1 / 2 : ℝ) / Fintype.card (Profile I r a)) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∃ P : Labeling V s a, RegularCells P (fun _ => q) δ ∧ EquitableCells P := by
  intro s
  induction s with
  | zero =>
    intro _ha _hδ _hbudget
    refine ⟨0, ?_⟩
    intro n _hn V _ _ _hsize
    let P := Labeling.rankZero V a
    exact ⟨P, RegularCells.of_rank_le_one P _ δ (by decide),
      EquitableCells.of_rank_le_one P (by decide)⟩
  | succ r ih =>
    intro ha hδ hbudget
    by_cases hr0 : r = 0
    · subst r
      refine ⟨0, ?_⟩
      intro n _hn V _ _ _hsize
      let P := Labeling.rankOne V ha1
      exact ⟨P, RegularCells.of_rank_le_one P _ δ (by decide),
        EquitableCells.of_rank_le_one P (by decide)⟩
    · have hr : 1 ≤ r := by omega
      have haold : ∀ j ∈ Finset.Icc 2 r, 0 < a j := by
        intro j hj
        exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
      have hδold : ∀ j ∈ Finset.Icc 2 r, 0 < δ j := by
        intro j hj
        exact hδ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
      obtain ⟨N0, hN0⟩ := ih haold hδold
        (fun t ht => hbudget t (ht.trans (Nat.le_succ r)))
      obtain ⟨N1, hN1⟩ := exists_regular_equitable_rank_extension_bound
        r q I a δ hr ha1 ha hq (fun j hj => (hδold j hj).le)
        (hδ (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      refine ⟨max N0 N1, ?_⟩
      intro n hn V _ _ hsize
      obtain ⟨P, hPreg, hPeq⟩ := hN0 n ((le_max_left _ _).trans hn) V hsize
      obtain ⟨Q, _hQP, hQreg, hQeq⟩ := hN1 n ((le_max_right _ _).trans hn)
        V hsize P hPreg hPeq (hbudget r (Nat.le_succ r))
      exact ⟨Q, hQreg, hQeq⟩

/-- Any fixed positive alphabet sizes and requested errors admit a full
actual equitable regular hierarchy on all sufficiently large equal classes.
Every formal global profile is realized, with uniformly balanced volume. -/
theorem exists_regular_equitable_hierarchy_bound (I : Type u) [Fintype I] [LinearOrder I]
    (s : ℕ) (a : ℕ → ℕ) (q : ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 s, 0 < δ j) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∃ P : Labeling V s a,
          RegularCells P (fun _ => q) δ ∧ EquitableCells P ∧
          (∀ p : Profile I s a,
            (1 / 2 : ℝ) * ((Fintype.card (∀ i, V i) : ℝ) /
                Fintype.card (Profile I s a)) ≤ (fiber P p).card ∧
            ((fiber P p).card : ℝ) ≤ (3 / 2 : ℝ) *
              ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) ∧
            (fiber P p).Nonempty) := by
  obtain ⟨ε, hε, hbudget⟩ := exists_small_hierarchy_errors I s a δ ha1 ha hδ
  obtain ⟨N0, hN0⟩ := exists_hierarchy_with_prefix_budgets I a q ε ha1 hq s ha
    (fun j hj => (hε j hj).1) hbudget
  refine ⟨max 1 N0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n hn V _ hsize
  have hnpos : 0 < n := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 N0)) hn
  let : ∀ i, Nonempty (V i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [hsize i]; exact hnpos)
  obtain ⟨P, hPreg, hPeq⟩ := hN0 n ((le_max_right _ _).trans hn) V hsize
  refine ⟨P, hPreg.mono_error (fun j hj => (hε j hj).2), hPeq, ?_⟩
  intro p
  have hb := card_fiber_relative_bounds_of_regularCells P (fun _ => q) ε ha1 ha
    (fun _ _ _ => hq) (fun j hj => (hε j hj).1.le) hPreg
    (σ := 1 / 2) (by norm_num) (hbudget s le_rfl) p
  have hp := fiber_nonempty_of_regularCells P (fun _ => q) ε ha1 ha
    (fun _ _ _ => hq) (fun j hj => (hε j hj).1.le) hPreg
    (σ := 1 / 2) (by norm_num) (hbudget s le_rfl) p
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hb
  exact ⟨hb.1, hb.2, hp⟩

/-- The prescribed number of cells above every compatible boundary is
attained by pairwise distinct nonempty actual cells. -/
theorem boundary_cells_full_of_profile_realization
    {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
    {s : ℕ} {a : ℕ → ℕ} (P : Labeling V s a)
    (hreal : ∀ p : Profile I s a, (fiber P p).Nonempty)
    (p : Profile I s a) (X : ↥(PartiteComplex.completeFaces (I := I) s)) :
    (∀ c : Fin (a X.val.card),
      (relation P (Function.update p X c) X.val).Nonempty) ∧
    (Finset.univ.image (fun c : Fin (a X.val.card) =>
      relation P (Function.update p X c) X.val)).card = a X.val.card := by
  exact ⟨fun c => relation_update_nonempty_of_fiber_nonempty P p X c (hreal _),
    card_image_relation_update_of_fibers_nonempty P p X hreal⟩

end SingletonTransfer.Regularity.ComplexPartition
