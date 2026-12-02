module

public import SingletonTransfer.Regularity.FiberRegularSplit
public import SingletonTransfer.Regularity.BoundaryVolumes
public import SingletonTransfer.Regularity.RankRegularity
public import SingletonTransfer.Regularity.RankEquitability

/-!
# Uniform regular equitable extension by one actual rank

Global profile counting makes every realized local boundary large. A common
class-order cutoff splits all of those boundaries into the new reciprocal
number of cells. Gluing their labels gives an actual higher-rank labeling
whose lower ranks are unchanged and whose full regularity and equitability
are proved from the actual relation identities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- One uniform size bound extends every admissible lower hierarchy, keeping
its old labels exactly and giving reciprocal-density regular cells at the
new rank. The old global counting budget is the only volume premise. -/
theorem exists_regular_equitable_rank_extension_bound
    (r q : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (a : ℕ → ℕ) (δ : ℕ → ℝ) (hr : 1 ≤ r)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    (hq : 0 < q) (hδ : ∀ j ∈ Finset.Icc 2 r, 0 ≤ δ j)
    (hnew : 0 < δ (r + 1)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V r a, RegularCells P (fun _ => q) δ → EquitableCells P →
          (∑ j ∈ Finset.Icc 2 r, ((Fintype.card I).choose j : ℝ) * δ j) ≤
            (1 / 2 : ℝ) / Fintype.card (Profile I r a) →
          ∃ Q : Labeling V (r + 1) a,
            Q.truncate (Nat.le_succ r) = P ∧
            RegularCells Q (fun _ => q) δ ∧ EquitableCells Q := by
  let : DecidableEq I := Classical.decEq I
  have haold : ∀ j ∈ Finset.Icc 2 r, 0 < a j := by
    intro j hj
    exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ r)⟩)
  have hatop : 0 < a (r + 1) := ha (r + 1)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let ρ : ℝ := (1 / 2 : ℝ) / Fintype.card (Profile I r a)
  have hL : (0 : ℝ) < Fintype.card (Profile I r a) :=
    Nat.cast_pos.mpr (card_profile_pos I r a ha1 haold)
  have hρ : 0 < ρ := div_pos (by norm_num) hL
  obtain ⟨N, hN⟩ := RandomSplit.exists_equitable_regular_fiber_split_bound.{u, v, u}
    (r + 1) (a (r + 1)) q I (by omega) hatop hnew hρ
  refine ⟨N, ?_⟩
  intro n hn V instV instNonempty hsize P hreg heq hbudget
  have hlocal (e : Face (r + 1) I) :
      ∃ L : LocalVertices V e.val → Fin (a (r + 1)),
        (∀ p : Profile I r a, ∀ c : Fin (a (r + 1)),
          ((relation P p e.val).filter (fun x => L x = c)).card =
            equitableTarget (relation P p e.val).card (a (r + 1)) c) ∧
        (∀ p : Profile I r a, ∀ c : Fin (a (r + 1)),
          (relation P p e.val).Nonempty →
          RegularOn ((relation P p e.val).filter (fun x => L x = c))
            (relation P p e.val) (FacePartition.FaceTest q e)
            ((a (r + 1) : ℝ)⁻¹) (δ (r + 1))) := by
    have hlarge (p : Profile e.val r a)
        (hp : (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty) :
        ρ * (n : ℝ) ^ (r + 1) ≤
          (labelCell (ofAssignment (P.restrict e.val)) p).card := by
      have h := local_labelCell_volume_pow_of_regularCells P (fun _ => q) δ
        ha1 haold (fun _ _ _ => hq) hδ hreg
        (σ := 1 / 2) (by norm_num) hbudget hsize e.val p hp
      simpa only [ρ, e.property, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h
    obtain ⟨L, hLsize, hLreg⟩ := hN n hn V (fun i => (hsize i).le) e
      (Profile e.val r a) (ofAssignment (P.restrict e.val)) hlarge
    have hcell (p : Profile I r a) :
        labelCell (ofAssignment (P.restrict e.val)) (restrictProfile p e.val) =
          relation P p e.val :=
      (local_labelCell_eq_fiber P e.val (restrictProfile p e.val)).trans
        (fiber_restrict_eq_relation P p e.val)
    refine ⟨L, ?_, ?_⟩
    · intro p c
      simpa only [hcell p] using hLsize (restrictProfile p e.val) c
    · intro p c hp
      have h := hLreg (restrictProfile p e.val) (by simpa only [hcell p] using hp) c
      simpa only [hcell p] using h
  choose L hLsize hLreg using hlocal
  refine ⟨P.extend L, P.truncate_extend L, ?_, ?_⟩
  · exact RegularCells.extend P L (fun _ => q) δ hreg (fun p e c hp => hLreg e p c hp)
  · exact EquitableCells.extend P L heq (fun p e c => hLsize e p c)

end SingletonTransfer.Regularity.ComplexPartition
