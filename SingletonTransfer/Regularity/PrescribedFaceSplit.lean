module

public import SingletonTransfer.Regularity.PrescribedSplitRegularity
public import SingletonTransfer.Regularity.EquitableFaceSplit

/-!
# Uniform face splitting with arbitrary prescribed cell sizes

The class-order cutoff precedes the actual source, boundary and all target
sizes. No positive lower bound on the individual colour probabilities is
needed; the ambient boundary is the only set with a volume hypothesis.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators
open FacePartition

universe u v

attribute [local instance] Classical.propDecidable

/-- All later prescribed integer sizes use the same uniform face-test cutoff. -/
theorem exists_prescribed_face_split_bound (k q s : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (hk : 1 ≤ k) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
          ρ * (n : ℝ) ^ k ≤ Ω.card →
          ∀ target : Fin q → ℕ, (∑ c, target c) = E.card →
            ∃ χ : E → Fin q,
              (∀ c, (cell E χ c).card = target c) ∧
              (∀ c B, FaceTest s e B → B ⊆ Ω →
                |((cell E χ c ∩ B).card : ℝ) -
                  ((target c : ℝ) / E.card) * (E ∩ B).card| ≤
                    ((q : ℝ) + 1) * θ * Ω.card) := by
  obtain ⟨N, hN⟩ := exists_uniform_face_split_budget.{u, v} k q s I hk hq hθ hρ
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e E Ω hEΩ hlarge target htarget
  obtain ⟨_hΩ, _hround, hfailure⟩ := hN n hn V hsize e E Ω hEΩ hlarge
  obtain ⟨χ, hcells, hcounts⟩ := exists_prescribed_split_test_counts E target htarget
    (fun B : faceTestFamily (V := V) s e => B.val)
    (mul_nonneg hθ.le (Nat.cast_nonneg Ω.card))
    (by simpa only [Fintype.card_coe] using hfailure)
  refine ⟨χ, hcells, ?_⟩
  intro c B hB _hBΩ
  simpa only [mul_assoc] using hcounts c ⟨B, (mem_faceTestFamily s e B).mpr hB⟩

end SingletonTransfer.Regularity.RandomSplit
