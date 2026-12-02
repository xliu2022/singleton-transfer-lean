module

public import SingletonTransfer.Regularity.RankRegularity
public import SingletonTransfer.Regularity.RankEquitability

/-!
Kernel checks for rank addition, dependent face labels, unchanged lower
boundaries and assembly of exact equitability with regularity.
-/

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase20RankChecks

attribute [local instance] Classical.propDecidable

private abbrev alph (j : ℕ) : ℕ := if j = 1 then 1 else 3
private abbrev Vertices (_ : Fin 3) := Fin 2
private def base : Labeling Vertices 1 alph := Labeling.rankOne Vertices (by simp [alph])

-- 1. The rank-zero hierarchy exists even with empty clusters and alphabets.
example : Nonempty (Labeling (fun _ : Fin 2 => Fin 0) 0 (fun _ => 0)) :=
  ⟨Labeling.rankZero _ _⟩

-- 2. The unary base has both required hierarchy properties for any tolerances.
example (q : Finset (Fin 3) → ℕ) (δ : ℕ → ℝ) :
    RegularCells base q δ ∧ EquitableCells base :=
  ⟨RegularCells.of_rank_le_one base q δ (by decide),
    EquitableCells.of_rank_le_one base (by decide)⟩

variable (L : ∀ e : Face 2 (Fin 3), LocalVertices Vertices e.val → Fin 3)

-- 3. Adding actual pair labels preserves the complete unary hierarchy exactly.
example : (base.extend L).truncate (by decide : 1 ≤ 2) = base :=
  Labeling.truncate_extend base L

-- 4. The prescribed new label is recovered after the dependent alphabet cast.
example (e : Face 2 (Fin 3)) (x : LocalVertices Vertices e.val) :
    Fin.cast (congrArg alph e.property) ((base.extend L).label (topFace e) x) = L e x := by
  rw [label_extend_top]
  apply Fin.ext
  rfl

-- 5. The new pair boundary is the actual fibre of the old local profile map.
example {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (P : Labeling V 1 alph) (M : ∀ e : Face 2 I, LocalVertices V e.val → Fin 3)
    (p : Profile I 2 alph) (e : Face 2 I) :
    lowerDomain (relation (P.extend M) p) e.val =
      fiber (P.restrict e.val)
        (restrictProfile (truncateProfile p (by decide : 1 ≤ 2)) e.val) := by
  rw [lowerDomain_extend_top, fiber_restrict_eq_relation]

-- 6. The actual new cell uses the new colour inside precisely that boundary.
example (p : Profile (Fin 3) 2 alph) (e : Face 2 (Fin 3)) :
    relation (base.extend L) p e.val =
      (relation base (truncateProfile p (by decide : 1 ≤ 2)) e.val).filter
        (fun x => L e x = topProfileLabel p e) :=
  relation_extend_top base L p e

-- 7. Exact fibre sizes on every old boundary give a fully equitable rank-two hierarchy.
example
    (hnew : ∀ p : Profile (Fin 3) 1 alph, ∀ e : Face 2 (Fin 3), ∀ c : Fin 3,
      ((relation base p e.val).filter (fun x => L e x = c)).card =
        equitableTarget (relation base p e.val).card 3 c) :
    EquitableCells (base.extend L) :=
  EquitableCells.extend base L (EquitableCells.of_rank_le_one base (by decide)) hnew

-- 8. Two-test regularity at density one third assembles with the retained unary layer.
example {I : Type} [Fintype I] [LinearOrder I] {V : I → Type} [∀ i, Fintype (V i)]
    (P : Labeling V 1 alph)
    (M : ∀ e : Face 2 I, LocalVertices V e.val → Fin 3)
    (hnew : ∀ p : Profile I 1 alph, ∀ e : Face 2 I, ∀ c : Fin 3,
      (relation P p e.val).Nonempty →
      RegularOn ((relation P p e.val).filter (fun x => M e x = c))
        (relation P p e.val) (FacePartition.FaceTest 2 e) (1 / 3) (1 / 100)) :
    RegularCells (P.extend M) (fun _ => 2) (fun _ => 1 / 100) := by
  apply RegularCells.extend P M (fun _ => 2) (fun _ => 1 / 100)
    (RegularCells.of_rank_le_one P _ _ (by decide))
  intro p e c hΩ
  simpa only [show alph 2 = 3 from rfl, Nat.cast_ofNat, one_div] using hnew p e c hΩ

-- 9. Divisibility removes the rounding discrepancy in an actual equitable hierarchy.
example {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (P : Labeling V 2 alph) (hP : EquitableCells P) (p : Profile I 2 alph)
    (e : Face 2 I) (hdiv : 3 ∣ (lowerDomain (relation P p) e.val).card) :
    (relation P p e.val).card = (lowerDomain (relation P p) e.val).card / 3 := by
  have h := hP.card_eq_div_of_dvd p (topFace e) (by rw [topFace_val, e.property])
    (by simpa only [topFace_val, e.property, show alph 2 = 3 from rfl] using hdiv)
  simpa only [topFace_val, e.property, show alph 2 = 3 from rfl] using h

-- 10. Repeated rank truncation has no effect beyond the final retained rank.
example (P : Labeling Vertices 3 alph) :
    (P.truncate (by decide : 1 ≤ 3)).truncate (by decide : 0 ≤ 1) =
      P.truncate (by decide : 0 ≤ 3) :=
  Labeling.truncate_trans P (by decide : 1 ≤ 3) (by decide : 0 ≤ 1)

end Phase20RankChecks
