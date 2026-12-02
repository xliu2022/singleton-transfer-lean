module

public import SingletonTransfer.Regularity.HierarchyExistence

/-!
Kernel applications of full prescribed-parameter hierarchy existence.
The requested final errors need not themselves satisfy the counting budget;
the construction's smaller internal errors supply all profile realizations.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition

namespace Phase20HierarchyChecks

attribute [local instance] Classical.propDecidable

private def alphabets (j : ℕ) : ℕ := if j = 1 then 1 else if j = 2 then 2 else 3

private theorem alphabets_pos (j : ℕ) : 0 < alphabets j := by
  unfold alphabets
  split_ifs <;> norm_num

-- 1. Adding the triple layer preserves all binary label choices and
-- increases the number of formal profiles for arbitrary finite indices.
example (I : Type) [Fintype I] :
    Fintype.card (Profile I 2 alphabets) ≤ Fintype.card (Profile I 3 alphabets) :=
  card_profile_mono_rank I alphabets (by norm_num [alphabets])
    (fun j _ => alphabets_pos j) (by decide)

-- 2. Even requested errors as large as one admit positive internal
-- tolerances making all three-rank prefix counting budgets valid.
example (I : Type) [Fintype I] :
    ∃ ε : ℕ → ℝ,
      (∀ j ∈ Finset.Icc 2 3, 0 < ε j ∧ ε j ≤ 1) ∧
      (∀ r : ℕ, r ≤ 3 →
        (∑ j ∈ Finset.Icc 2 r, ((Fintype.card I).choose j : ℝ) * ε j) ≤
          (1 / 2 : ℝ) / Fintype.card (Profile I r alphabets)) := by
  exact exists_small_hierarchy_errors I 3 alphabets (fun _ => 1)
    (by norm_num [alphabets]) (fun j _ => alphabets_pos j) (by intros; norm_num)

-- 3. The complete actual hierarchy has two pair colours and three triple
-- colours, regular against five tests, with every full profile realized.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∃ P : Labeling V 3 alphabets,
          RegularCells P (fun _ => 5) (fun _ => 1 / 100) ∧ EquitableCells P ∧
          (∀ p : Profile I 3 alphabets, (fiber P p).Nonempty) := by
  obtain ⟨N, hNpos, hN⟩ := exists_regular_equitable_hierarchy_bound I 3 alphabets 5
    (fun _ => 1 / 100) (by norm_num [alphabets]) (fun j _ => alphabets_pos j)
    (by decide) (by intros; norm_num)
  refine ⟨N, hNpos, ?_⟩
  intro n hn V instV hsize
  obtain ⟨P, hreg, heq, hvol⟩ := hN n hn V hsize
  exact ⟨P, hreg, heq, fun p => (hvol p).2.2⟩

-- 4. The existential construction gives three genuinely nonempty distinct
-- cells above every triple boundary, not merely three formal label names.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∃ P : Labeling V 3 alphabets, EquitableCells P ∧
          ∀ p : Profile I 3 alphabets,
            ∀ X : ↥(PartiteComplex.completeFaces (I := I) 3), X.val.card = 3 →
              (∀ c : Fin (alphabets X.val.card),
                (relation P (Function.update p X c) X.val).Nonempty) ∧
              (Finset.univ.image (fun c : Fin (alphabets X.val.card) =>
                relation P (Function.update p X c) X.val)).card = 3 := by
  obtain ⟨N, _hNpos, hN⟩ := exists_regular_equitable_hierarchy_bound I 3 alphabets 5
    (fun _ => 1 / 10) (by norm_num [alphabets]) (fun j _ => alphabets_pos j)
    (by decide) (by intros; norm_num)
  refine ⟨N, ?_⟩
  intro n hn V instV hsize
  obtain ⟨P, _hreg, heq, hvol⟩ := hN n hn V hsize
  refine ⟨P, heq, ?_⟩
  intro p X hX
  obtain ⟨hfull, hcount⟩ := boundary_cells_full_of_profile_realization P
    (fun p => (hvol p).2.2) p X
  refine ⟨hfull, hcount.trans ?_⟩
  rw [hX]
  rfl

-- 5. Rank zero retains the full Cartesian product, including isolated
-- coordinates; its only profile does not impose a relation constraint.
example {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (p : Profile I 0 alphabets) :
    fiber (Labeling.rankZero V alphabets) p = Finset.univ := by
  ext x
  simp only [mem_fiber, Finset.mem_univ, iff_true]
  funext X
  have hX := (PartiteComplex.mem_completeFaces 0 X.val).mp X.property
  omega

-- 6. Weakening only the final errors preserves the hierarchy's actual labels.
example {I : Type} [Fintype I] [LinearOrder I] {V : I → Type}
    [∀ i, Fintype (V i)] (P : Labeling V 3 alphabets)
    (h : RegularCells P (fun _ => 5) (fun _ => 1 / 1000)) :
    RegularCells P (fun _ => 5) (fun _ => 1 / 10) := by
  exact h.mono_error (by intros; norm_num)

end Phase20HierarchyChecks
