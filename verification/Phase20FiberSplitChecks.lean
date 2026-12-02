module

public import SingletonTransfer.Regularity.RankExtensionExistence

/-!
Kernel applications of fibrewise label gluing and uniform regular splitting.
The concrete examples retain an unused old colour and use different local
colour rules on the two nonempty old fibres.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.RandomSplit
open SingletonTransfer.Regularity.FacePartition
open SingletonTransfer.Regularity.ComplexPartition

namespace Phase20FiberSplitChecks

attribute [local instance] Classical.propDecidable

private def oldLabel (x : Fin 6) : Fin 3 := if x.val < 3 then 0 else 1

private def localLabel (p : Fin 3) (x : labelCell oldLabel p) : Fin 2 :=
  ⟨(x.val.val + if p = 1 then 1 else 0) % 2, Nat.mod_lt _ (by decide)⟩

private def newLabel : Fin 6 → Fin 2 := glueFiberLabels oldLabel localLabel

private theorem oldCells (p : Fin 3) : labelCell oldLabel p =
    if p = 0 then {0, 1, 2} else if p = 1 then {3, 4, 5} else ∅ := by
  ext x
  fin_cases p <;> fin_cases x <;> simp [oldLabel]

private theorem newCells (p : Fin 3) (c : Fin 2) :
    (labelCell oldLabel p).filter (fun x => newLabel x = c) =
      if p = 0 then (if c = 0 then {0, 2} else {1})
      else if p = 1 then (if c = 0 then {3, 5} else {4}) else ∅ := by
  ext x
  fin_cases p <;> fin_cases c <;> fin_cases x <;>
    simp [oldLabel, newLabel, glueFiberLabels, localLabel]

-- 1. Local functions genuinely depend on the old fibre; an unused old colour stays empty.
example : labelCell (fun x => (oldLabel x, newLabel x)) (0, 0) = {0, 2} ∧
    labelCell (fun x => (oldLabel x, newLabel x)) (1, 0) = {3, 5} ∧
    labelCell (fun x => (oldLabel x, newLabel x)) (2, 0) = ∅ := by
  constructor
  · ext x
    fin_cases x <;> simp [oldLabel, newLabel, glueFiberLabels, localLabel]
  · constructor <;> ext x <;> fin_cases x <;>
      simp [oldLabel, newLabel, glueFiberLabels, localLabel]

-- 2. Both three-point old fibres have exact targets 2,1; the unused fibre has 0,0.
example (p : Fin 3) (c : Fin 2) :
    ((labelCell oldLabel p).filter (fun x => newLabel x = c)).card =
      equitableTarget (labelCell oldLabel p).card 2 c := by
  rw [newCells, oldCells]
  fin_cases p <;> fin_cases c <;> norm_num [equitableTarget]

-- 3. Gluing identifies the resulting set with the actual mapped local cell.
example (p : Fin 3) (c : Fin 2) :
    (labelCell oldLabel p).filter (fun x => newLabel x = c) =
      RandomSplit.cell (labelCell oldLabel p) (localLabel p) c :=
  filter_glueFiberLabels oldLabel localLabel p c

-- 4. Each old fibre remains a disjoint, complete union of its new cells.
example (p : Fin 3) :
    Finset.univ.biUnion (fun c => (labelCell oldLabel p).filter (fun x => newLabel x = c)) =
      labelCell oldLabel p ∧
    Disjoint ((labelCell oldLabel p).filter (fun x => newLabel x = 0))
      ((labelCell oldLabel p).filter (fun x => newLabel x = 1)) := by
  constructor
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨newLabel x, hx, rfl⟩⟩
  · apply Finset.disjoint_left.mpr
    intro x h0 h1
    have h : (0 : Fin 2) = 1 :=
      (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
    norm_num at h

-- 5. Recording the old and new labels preserves the old partition.
example : oldLabel.FactorsThrough (fun x => (oldLabel x, newLabel x)) :=
  pairLabels_factorsThrough oldLabel newLabel

-- 6. The empty point space can glue into an empty new alphabet.
example : ∃ t : Fin 0 → Fin 0, Function.Injective t := by
  let b : Fin 0 → Fin 0 := fun x => Fin.elim0 x
  let χ : ∀ p, labelCell b p → Fin 0 := fun p => Fin.elim0 p
  exact ⟨glueFiberLabels b χ, fun x => Fin.elim0 x⟩

-- 7. Full-source zero discrepancy includes the empty test exactly.
example (Ω : Finset (Fin 5)) : DiscrepancyOn Ω Ω (fun _ => True) 1 0 :=
  discrepancyOn_self Ω _

-- 8. The corresponding zero-error regularity claim would fail on the empty test.
example (Ω : Finset (Fin 5)) : ¬ RegularOn Ω Ω (fun _ => True) 1 0 := by
  intro h
  have ht := h ∅ trivial (Finset.empty_subset Ω) (by simp)
  norm_num at ht

-- 9. A 1/100 count discrepancy gives reciprocal-density regularity with error 1/10.
example {X : Type} [DecidableEq X] {E Ω : Finset X} {test : Finset X → Prop}
    (hΩ : Ω.Nonempty)
    (hcount : ∀ T, test T → T ⊆ Ω →
      |((E ∩ T).card : ℝ) - T.card / (3 : ℝ)| ≤ (1 / 100 : ℝ) * Ω.card) :
    RegularOn E Ω test (3 : ℝ)⁻¹ (1 / 10) := by
  exact regularOn_of_full_split_counts hΩ (by norm_num) (by norm_num) hcount

-- 10. The cutoff precedes arbitrary old labels and simultaneously regularizes every fibre.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face 3 I) (B : Type) (b : LocalVertices V e.val → B),
          (∀ p, (labelCell b p).Nonempty →
            (1 / 8 : ℝ) * (n : ℝ) ^ 3 ≤ (labelCell b p).card) →
          ∃ t : LocalVertices V e.val → Fin 2,
            (∀ p c, ((labelCell b p).filter (fun x => t x = c)).card =
              equitableTarget (labelCell b p).card 2 c) ∧
            (∀ p, (labelCell b p).Nonempty → ∀ c,
              RegularOn ((labelCell b p).filter (fun x => t x = c))
                (labelCell b p) (FaceTest 2 e) (2 : ℝ)⁻¹ (1 / 10)) := by
  exact exists_equitable_regular_fiber_split_bound 3 2 2 I (by decide) (by decide)
    (γ := 1 / 10) (ρ := 1 / 8) (by norm_num) (by norm_num)

private def threePairColours (j : ℕ) : ℕ := if j = 1 then 1 else 3

-- 11. An arbitrary rank-one labeling extends to an actual regular equitable
-- three-colour pair layer, with one cutoff before all equal-sized clusters.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V 1 threePairColours,
          ∃ Q : Labeling V 2 threePairColours,
            Q.truncate (by decide : 1 ≤ 2) = P ∧
            RegularCells Q (fun _ => 2) (fun _ => 1 / 100) ∧ EquitableCells Q := by
  obtain ⟨N, hN⟩ := exists_regular_equitable_rank_extension_bound
    1 2 I threePairColours (fun _ => 1 / 100) (by decide)
    (by norm_num [threePairColours])
    (by intro j hj; have hj2 : j = 2 := by simpa using hj
        subst j; norm_num [threePairColours])
    (by decide) (by intro j hj; norm_num) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn V instV instNonempty hsize P
  apply hN n hn V hsize P
  · intro p X hX hX1
    omega
  · exact EquitableCells.of_rank_le_one P le_rfl
  · norm_num
    positivity

end Phase20FiberSplitChecks
