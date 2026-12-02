module

public import SingletonTransfer.Regularity.RefinedBoundarySplit

/-!
Kernel checks for old-colour restriction and the uniform refinement theorem.
The concrete example has unequal old colour masses. Its new cells are exact
shares of those old colours, and need not be globally equitable on the boundary.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.RandomSplit
open SingletonTransfer.Regularity.FacePartition
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase21BoundarySplitChecks

attribute [local instance] Classical.propDecidable

-- 1. Source restriction is exact even when the ambient or a test is empty.
example {X : Type} [DecidableEq X] {E Ω : Finset X}
    {test : Finset X → Prop} {d δ : ℝ} :
    RegularOn (E ∩ Ω) Ω test d δ ↔ RegularOn E Ω test d δ :=
  regularOn_inter_ambient_iff

-- 2. A boundary occupying one fifth of the whole space incurs the stated slicing loss.
example {X : Type} [Fintype X] [DecidableEq X] {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d : ℝ}
    (h : RegularOn E Ω test d (1 / 100)) (hsub : Ω' ⊆ Ω)
    (hsize : (1 / 5 : ℝ) * Fintype.card X ≤ Ω'.card) :
    RegularOn (E ∩ Ω') Ω' test d (1 / 20) := by
  convert h.slice_of_card_univ hsub (by norm_num) (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num) hsize using 1
  norm_num

-- 3. The density displacement itself does not incur that slicing factor.
example {X : Type} [Fintype X] [DecidableEq X] {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d : ℝ}
    (h : RegularOn E Ω test d (1 / 100)) (hsub : Ω' ⊆ Ω)
    (hsize : (1 / 5 : ℝ) * Fintype.card X ≤ Ω'.card) (htest : test Ω') :
    |relativeDensity E Ω' - d| ≤ 1 / 100 := by
  exact h.slice_density_le_of_card_univ hsub (by norm_num) hsize htest (by norm_num)

private def oldColour (x : Fin 4) : Fin 2 := if x.val < 3 then 0 else 1

private def splitColour (x : Fin 4) : Fin 2 :=
  if x.val < 3 then ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ else 0

private def combinedColour (x : Fin 4) : Fin (2 * 2) :=
  finProdFinEquiv (oldColour x, splitColour x)

private theorem oldCells (c : Fin 2) :
    labelCell oldColour c = if c = 0 then {0, 1, 2} else {3} := by
  ext x
  fin_cases c <;> fin_cases x <;> simp [oldColour]

private theorem combinedCells (c j : Fin 2) :
    labelCell combinedColour (finProdFinEquiv (c, j)) =
      if c = 0 then (if j = 0 then {0, 2} else {1})
      else if j = 0 then {3} else ∅ := by
  ext x
  simp only [mem_labelCell, combinedColour, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq]
  fin_cases c <;> fin_cases j <;> fin_cases x <;> simp [oldColour, splitColour]

-- 4. The actual flat new label recovers the old colour without changing a point.
example (x : Fin 4) : (finProdFinEquiv.symm (combinedColour x)).1 = oldColour x :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (oldColour x, splitColour x))

-- 5. Unequal old masses 3,1 are split into their exact respective shares 2,1 and 1,0.
example (c j : Fin 2) :
    (labelCell combinedColour (finProdFinEquiv (c, j))).card =
      equitableTarget (labelCell oldColour c).card 2 j := by
  rw [combinedCells, oldCells]
  fin_cases c <;> fin_cases j <;> norm_num [equitableTarget]

-- 6. Exact shares within old colours do not assert exact equity across the whole boundary.
example : (labelCell combinedColour (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))).card ≠
    equitableTarget 4 4 (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) := by
  rw [combinedCells]
  norm_num [equitableTarget]

-- 7. The cardinality deviation estimate includes both source error and one-point rounding.
example {X : Type} [DecidableEq X] {E Ω S : Finset X}
    (hsize : S.card = equitableTarget E.card 3 0)
    (hcount : |(E.card : ℝ) - (1 / 2) * Ω.card| ≤ (1 / 100) * Ω.card) :
    |(S.card : ℝ) - (1 / 6) * Ω.card| ≤ (1 / 300) * Ω.card + 1 := by
  convert equitable_split_card_deviation (by decide : 0 < 3) 0 hsize hcount using 1 <;>
    norm_num

-- 8. Coherent three-face boundaries are legitimate two-tests.
example {I : Type} [Fintype I] [LinearOrder I] {V : I → Type}
    [∀ i, Fintype (V i)] {s : ℕ} {a : ℕ → ℕ}
    (P : Labeling V s a) (p : Profile I s a) (e : Face 3 I) :
    FaceTest 2 e (lowerDomain (relation P p) e.val) :=
  lowerDomain_isFaceTest P p e (by decide) (by decide)

-- 9. Any old colour is selected on the same new boundary by changing only its own label.
example {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    {s : ℕ} {a b : ℕ → ℕ} {P : Labeling V s a} {Q : Labeling V s b}
    (hQP : Q.Refines P) (p : Set.range (ofAssignment Q))
    (X : ↥(completeFaces (I := I) s)) (c : Fin (a X.val.card)) :
    relation P (Function.update (hQP.coarseProfile p) X c) X.val ∩
        lowerDomain (relation Q p.val) X.val =
      (lowerDomain (relation Q p.val) X.val).filter (fun x => P.label X x = c) :=
  relation_update_inter_refined_lowerDomain_eq_filter hQP p X c

-- 10. A single cutoff precedes arbitrary boundary labels and actual old colours.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face 3 I) (B : Type) (b : LocalVertices V e.val → B)
          (f : LocalVertices V e.val → Fin 2),
          (∀ p, (labelCell b p).Nonempty →
            (1 / 8 : ℝ) * (n : ℝ) ^ 3 ≤ (labelCell b p).card) →
          (∀ p, (labelCell b p).Nonempty → ∀ c,
            RegularOn (labelCell f c) (labelCell b p) (FaceTest 2 e)
              (2 : ℝ)⁻¹ (1 / 100000)) →
          ∃ g : LocalVertices V e.val → Fin (2 * 3),
            (∀ x, (finProdFinEquiv.symm (g x)).1 = f x) ∧
            (∀ p c j,
              ((labelCell b p).filter (fun x => g x = finProdFinEquiv (c, j))).card =
                equitableTarget (labelCell (fun x => (b x, f x)) (p, c)).card 3 j) ∧
            (∀ p, (labelCell b p).Nonempty → ∀ c j,
              RegularOn ((labelCell b p).filter (fun x => g x = finProdFinEquiv (c, j)))
                (labelCell b p) (FaceTest 2 e) (6 : ℝ)⁻¹ (1 / 100)) ∧
            (∀ p, (labelCell b p).Nonempty → FaceTest 2 e (labelCell b p) → ∀ c j,
              |(((labelCell b p).filter
                  (fun x => g x = finProdFinEquiv (c, j))).card : ℝ) -
                  (labelCell b p).card / (6 : ℝ)| ≤
                (1 / 300000 : ℝ) * (labelCell b p).card + 1) := by
  obtain ⟨N, hN⟩ := exists_equitable_regular_colour_refinement_bound
    3 2 3 2 I (by decide) (by decide) (by decide)
    (θ := 1 / 100000) (ρ := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e B b f hlarge hreg
  simpa only [Nat.cast_ofNat, show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num,
    show (1 / 100000 : ℝ) / 3 = 1 / 300000 by norm_num] using
    hN n hn V hsize e B b f hlarge (1 / 100000) (1 / 100)
      (by norm_num) (by norm_num) (by norm_num) hreg

end Phase21BoundarySplitChecks
