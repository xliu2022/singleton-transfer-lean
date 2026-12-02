module

public import SingletonTransfer.Constructions.CSPLinearSatisfiability

/-!
# Simultaneous pattern realization by the actual tagged linear rows

For every coloring of the lifted vertices, a single majority label at each
base vertex is realized by a row in every prescribed tag block. This keeps
the actual witnesses needed to compile whole colored patterns.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteCSP

open Finset LinearBoxHitter

theorem exists_matching_rows {k t q : ℕ} (hq : 0 < q)
    (σ : Fin t × Fin (liftOrder k t q) → Fin q) :
    ∃ τ : Fin t → Fin q, ∀ c : PotentialClause k t q,
      ∃ r ∈ liftRows k t q, r (Fin.last t) ∈ tagBlock c ∧
        ∀ v : Fin t, σ (v, r v.castSucc) = τ v := by
  classical
  choose τ hτ using (fun v : Fin t => exists_majority_label hq
    (fun j : Fin (liftOrder k t q) => σ (v, j)))
  refine ⟨τ, ?_⟩
  intro c
  let A : Fin (t + 1) → Finset (Fin (liftOrder k t q)) :=
    Fin.snoc (fun v => univ.filter (fun j => σ (v, j) = τ v)) (tagBlock c)
  have hA : LargeBox (liftDenominator k t q) A := by
    intro j
    refine Fin.lastCases ?_ (fun v => ?_) j
    · simpa only [A, Fin.snoc_last] using tagBlock_large c
    · simp only [A, Fin.snoc_castSucc]
      exact (hτ v).trans (Nat.mul_le_mul_right _ (labelCount_le_liftDenominator k t q))
  obtain ⟨r, hr, hrow⟩ := (liftRows_spec k t q).2 A hA
  refine ⟨r, hr, ?_, ?_⟩
  · simpa only [A, Fin.snoc_last] using hrow (Fin.last t)
  · intro v
    have hmem : r v.castSucc ∈
        univ.filter (fun j : Fin (liftOrder k t q) => σ (v, j) = τ v) := by
      simpa only [A, Fin.snoc_castSucc] using hrow v.castSucc
    exact (mem_filter.mp hmem).2

end SingletonTransfer.FiniteCSP
