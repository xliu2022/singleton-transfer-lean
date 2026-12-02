module

public import SingletonTransfer.Algorithms.UniformTupleLawSolver
public import SingletonTransfer.Palette.HigherFaceCliqueMarginals

/-! # Deciding exact colored-clique marginals by actual rational linear feasibility -/

@[expose] public section

namespace SingletonTransfer.FacePalette

open Finset
open scoped BigOperators

universe u

variable {k n T : ℕ} {C : ProperFace k (Fin n) → Type u}
  [∀ J, Fintype (C J)] [∀ J, DecidableEq (C J)]

def cliqueDecision (P : FacePalette k (Fin n) C) (U : Finset (Fin n)) : Bool :=
  decide (∃ p : Profile C, ∀ e : Face k (Fin n), e.val ⊆ U → restrict C p e ∈ P.allowed e)

@[simp] theorem cliqueDecision_eq_true (P : FacePalette k (Fin n) C) (U : Finset (Fin n)) :
    P.cliqueDecision U = true ↔ P.IsClique U := by
  simp only [cliqueDecision, decide_eq_true_eq, IsClique]

def finiteCliqueTuples (P : FacePalette k (Fin n) C) (T : ℕ) : Finset (Fin T → Fin n) :=
  univ.filter fun t => Function.Injective t ∧ P.cliqueDecision (KGraph.tupleEdge t) = true

theorem finiteCliqueTuples_eq (P : FacePalette k (Fin n) C) :
    P.finiteCliqueTuples T = P.cliqueTuples T := by
  ext t
  simp only [finiteCliqueTuples, mem_filter, mem_univ, true_and, cliqueDecision_eq_true,
    mem_cliqueTuples]

theorem uniformCliqueMarginals_iff_tupleLaw (P : FacePalette k (Fin n) C) :
    P.UniformCliqueMarginals T ↔ ∃ ν, UniformTupleLaw.Holds (P.finiteCliqueTuples T) ν := by
  rw [finiteCliqueTuples_eq]
  constructor
  · rintro ⟨ν, hν, hsupp, hmarg⟩
    refine ⟨ν, hν.1, ?_, hν.2, ?_⟩
    · intro t ht
      by_contra hn
      exact ht (hsupp t hn)
    · intro d a
      simpa only [Reduced.Sampling.uniformWeight, Fintype.card_fin] using hmarg d a
  · rintro ⟨ν, hpos, hsupp, htotal, hmarg⟩
    refine ⟨ν, ⟨hpos, htotal⟩, ?_, ?_⟩
    · intro t ht
      by_contra hn
      exact ht (hsupp t hn)
    · intro d a
      simpa only [Reduced.Sampling.uniformWeight, Fintype.card_fin] using hmarg d a

def marginalCertificate (P : FacePalette k (Fin n) C) (T : ℕ) : Option (Fin (n ^ T) → ℚ) :=
  UniformTupleLaw.solve (P.finiteCliqueTuples T)

theorem marginalCertificate_isSome_iff (P : FacePalette k (Fin n) C) :
    (P.marginalCertificate T).isSome = true ↔ P.UniformCliqueMarginals T := by
  rw [marginalCertificate, UniformTupleLaw.solve_isSome_iff,
    uniformCliqueMarginals_iff_tupleLaw]

instance decidableUniformCliqueMarginals (P : FacePalette k (Fin n) C) :
    Decidable (P.UniformCliqueMarginals T) :=
  decidable_of_iff ((P.marginalCertificate T).isSome = true) P.marginalCertificate_isSome_iff

theorem marginalCertificate_some_spec (P : FacePalette k (Fin n) C)
    {ν : Fin (n ^ T) → ℚ} (h : P.marginalCertificate T = some ν) :
    (∀ i, 0 ≤ ν i) ∧
    (∀ i, i ∉ UniformTupleLaw.support (P.finiteCliqueTuples T) → ν i = 0) ∧
    (∑ i, ν i) = 1 ∧
    ∀ i, (∑ j, UniformTupleLaw.coefficient i j * ν j) = UniformTupleLaw.rightHandSide i :=
  UniformTupleLaw.solve_some_spec (P.finiteCliqueTuples T) h

end SingletonTransfer.FacePalette
