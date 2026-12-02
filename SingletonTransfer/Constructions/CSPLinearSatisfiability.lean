module

public import SingletonTransfer.Constructions.CSPLinearLift
public import SingletonTransfer.Constructions.CSPMajority
public import Mathlib.Data.Fin.Tuple.Basic

/-! Every satisfying assignment of the linear lift descends by majority. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Finset LinearBoxHitter

variable {k t q : ℕ}

theorem satisfiable_of_linearLift (hq : 0 < q) (C : System k (Fin t) (Fin q))
    (hD : (linearLift C).Satisfiable) : C.Satisfiable := by
  classical
  obtain ⟨σ,hσ⟩ := hD
  choose τ hτ using (fun v : Fin t => exists_majority_label hq
    (fun j : Fin (liftOrder k t q) => σ (v,j)))
  refine ⟨τ, ?_⟩
  intro ℓ x hx
  by_contra hn
  push Not at hn
  let A : Fin (t+1) → Finset (Fin (liftOrder k t q)) :=
    Fin.snoc (fun v => univ.filter (fun j => σ (v,j) = τ v)) (tagBlock (ℓ,x))
  have hA : LargeBox (liftDenominator k t q) A := by
    intro j
    refine Fin.lastCases ?_ (fun v => ?_) j
    · simpa only [A, Fin.snoc_last] using tagBlock_large (ℓ,x)
    · simp only [A, Fin.snoc_castSucc]
      exact (hτ v).trans (Nat.mul_le_mul_right _ (labelCount_le_liftDenominator k t q))
  obtain ⟨r,hr,hrow⟩ := (liftRows_spec k t q).2 A hA
  have htag : r (Fin.last t) ∈ tagBlock (ℓ,x) := by
    simpa only [A, Fin.snoc_last] using hrow (Fin.last t)
  have hclause : rowClause x r ∈ (linearLift C).relations ℓ :=
    (mem_linearLift C ℓ _).mpr ⟨x,hx,r,hr,htag,rfl⟩
  obtain ⟨i,hi⟩ := hσ ℓ (rowClause x r) hclause
  have hmem : r (x i).castSucc ∈
      univ.filter (fun j : Fin (liftOrder k t q) => σ (x i,j) = τ (x i)) := by
    simpa only [A, Fin.snoc_castSucc] using hrow (x i).castSucc
  exact hi ((mem_filter.mp hmem).2.trans (hn i))

theorem linearLift_satisfiable_iff (hq : 0 < q) (C : System k (Fin t) (Fin q)) :
    (linearLift C).Satisfiable ↔ C.Satisfiable :=
  ⟨satisfiable_of_linearLift hq C,
    fun h => System.Satisfiable.of_hom (linearLift_hom C) h⟩

/-- A single explicit order works for every finite template of the given sizes.
The projection preserves constraints and satisfiability is exactly preserved. -/
theorem exists_uniform_linear_lift (k t q : ℕ) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ C : System k (Fin t) (Fin q),
      ∃ D : System k (Fin t × Fin n) (Fin q),
        D.IsLinear ∧ D.Hom C Prod.fst ∧ (D.Satisfiable ↔ C.Satisfiable) := by
  refine ⟨liftOrder k t q, liftOrder_pos k t q, ?_⟩
  intro C
  exact ⟨linearLift C, linearLift_isLinear C, linearLift_hom C, linearLift_satisfiable_iff hq C⟩

end SingletonTransfer.FiniteCSP
