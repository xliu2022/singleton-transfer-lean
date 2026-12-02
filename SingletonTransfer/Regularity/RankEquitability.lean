module

public import SingletonTransfer.Regularity.RankExtension
public import SingletonTransfer.Regularity.EquitableLabels

/-!
# Exact equitability in actual label hierarchies

Each higher face is divided equitably inside its own actual lower boundary.
Adding one rank preserves all previous equal-size conditions and uses the
new rank's exact quotient-and-remainder fibre sizes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {r s : ℕ} {a : ℕ → ℕ}

/-- Every higher-rank cell attains the explicit equitable size inside its
actual lower boundary. -/
def EquitableCells (P : Labeling V s a) : Prop :=
  ∀ p : Profile I s a, ∀ X : ↥(completeFaces (I := I) s), 2 ≤ X.val.card →
    (relation P p X.val).card =
      equitableTarget (lowerDomain (relation P p) X.val).card (a X.val.card) (p X)

/-- No higher-rank equitability condition is imposed at rank zero or one. -/
theorem EquitableCells.of_rank_le_one (P : Labeling V s a) (hs : s ≤ 1) :
    EquitableCells P := by
  intro p X hX
  have hXs := ((mem_completeFaces s X.val).mp X.property).2
  omega

/-- Every actual cell has one of the two adjacent integer target sizes. -/
theorem EquitableCells.card_eq_div_or_add_one {P : Labeling V s a}
    (hP : EquitableCells P) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card) :
    (relation P p X.val).card = (lowerDomain (relation P p) X.val).card / a X.val.card ∨
      (relation P p X.val).card =
        (lowerDomain (relation P p) X.val).card / a X.val.card + 1 := by
  rw [hP p X hX]
  exact equitableTarget_eq_div_or_add_one _ _ _

theorem EquitableCells.card_bounds {P : Labeling V s a}
    (hP : EquitableCells P) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card) :
    (lowerDomain (relation P p) X.val).card / a X.val.card ≤ (relation P p X.val).card ∧
      (relation P p X.val).card ≤ (lowerDomain (relation P p) X.val).card / a X.val.card + 1 := by
  rw [hP p X hX]
  exact equitableTarget_bounds _ _ _

/-- Divisible boundary size makes every cell size exactly equal. -/
theorem EquitableCells.card_eq_div_of_dvd {P : Labeling V s a}
    (hP : EquitableCells P) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card)
    (hdiv : a X.val.card ∣ (lowerDomain (relation P p) X.val).card) :
    (relation P p X.val).card = (lowerDomain (relation P p) X.val).card / a X.val.card := by
  rw [hP p X hX]
  exact equitableTarget_eq_div_of_dvd hdiv _

/-- Enough points in a boundary guarantee a nonempty actual cell. -/
theorem EquitableCells.relation_nonempty {P : Labeling V s a}
    (hP : EquitableCells P) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card)
    (hsize : a X.val.card ≤ (lowerDomain (relation P p) X.val).card) :
    (relation P p X.val).Nonempty := by
  apply Finset.card_pos.mp
  rw [hP p X hX]
  exact equitableTarget_pos (Nat.zero_lt_of_lt (p X).isLt) hsize (p X)

private theorem equitableTarget_cast (N : ℕ) {m n : ℕ} (h : m = n) (c : Fin m) :
    equitableTarget N n (Fin.cast h c) = equitableTarget N m c := by
  subst n
  rfl

/-- Exact equitable sizes on each new boundary extend the full hierarchy's
equitability without changing any previous layer. -/
theorem EquitableCells.extend (P : Labeling V r a)
    (L : ∀ e : Face (r + 1) I, LocalVertices V e.val → Fin (a (r + 1)))
    (hP : EquitableCells P)
    (hnew : ∀ p : Profile I r a, ∀ e : Face (r + 1) I, ∀ c : Fin (a (r + 1)),
      ((relation P p e.val).filter (fun x => L e x = c)).card =
        equitableTarget (relation P p e.val).card (a (r + 1)) c) :
    EquitableCells (P.extend L) := by
  intro p X hX
  let p0 := truncateProfile p (Nat.le_succ r)
  have hXs := ((mem_completeFaces (r + 1) X.val).mp X.property).2
  by_cases hlow : X.val.card ≤ r
  · let Y : ↥(completeFaces (I := I) r) :=
      ⟨X.val, (mem_completeFaces r X.val).mpr ⟨by omega, hlow⟩⟩
    rw [relation_extend_lower P L p X.val hlow,
      lowerDomain_extend P L p X.val hXs]
    exact hP p0 Y hX
  · have hcard : X.val.card = r + 1 := by omega
    let e : Face (r + 1) I := ⟨X.val, hcard⟩
    have hc := hnew p0 e (topProfileLabel p e)
    rw [← relation_extend_top P L p e, ← lowerDomain_extend_top P L p e] at hc
    refine hc.trans ?_
    exact equitableTarget_cast _ (congrArg a hcard) (p X)

end SingletonTransfer.Regularity.ComplexPartition
