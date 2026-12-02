module

public import SingletonTransfer.Regularity.EquitableFaceSplit

/-!
# Face splitting uniform over all bounded index sets

The concentration cutoff uses only an upper bound for the number of vertex
classes. It is selected before the finite index type itself, as well as before
the vertex classes, source, and actual ambient polyad.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators
open FacePartition

universe u v

attribute [local instance] Classical.propDecidable

/-- One concentration cutoff works for every finite ordered index type with
at most `t` elements. No equivalence or choice of a concrete index type is
required before choosing the cutoff. -/
theorem exists_cardinal_uniform_face_split_budget (k q s t : ℕ)
    (hk : 1 ≤ k) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ (I : Type u) [Fintype I] [LinearOrder I],
      Fintype.card I ≤ t → ∀ n : ℕ, N ≤ n →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) ≤ n) →
          ∀ (e : Face k I) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
            ρ * (n : ℝ) ^ k ≤ Ω.card →
            Ω.Nonempty ∧ (q : ℝ) ≤ θ * Ω.card ∧
            (E.Nonempty → 2 * (q : ℝ) * ((faceTestFamily (V := V) s e).card + 1) *
              Real.exp (-2 * (θ * Ω.card) ^ 2 / E.card) < 1) := by
  obtain ⟨N, hN⟩ := SplitSizeBounds.eventually_small_failure
    (C := s * t.choose (k - 1))
    (a := θ * ρ) (b := 2 * θ ^ 2 * ρ)
    hk hq (mul_pos hθ hρ) (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hθ)) hρ)
  refine ⟨N, ?_⟩
  intro I _ _ hI n hn V _ hsize e E Ω hEΩ hlarge
  obtain ⟨hnpos, hround, htail⟩ := hN n hn
  have hΩpos : (0 : ℝ) < Ω.card :=
    (mul_pos hρ (pow_pos (Nat.cast_pos.mpr hnpos) _)).trans_le hlarge
  refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp hΩpos), ?_, ?_⟩
  · have hscale := mul_le_mul_of_nonneg_left hlarge hθ.le
    exact hround.trans (by simpa only [mul_assoc] using hscale)
  · intro hE
    have htestNat : (faceTestFamily (V := V) s e).card ≤
        2 ^ (s * t.choose (k - 1) * n ^ (k - 1)) := by
      apply (card_faceTestFamily_le_pow hsize s e).trans
      apply Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s (Nat.choose_le_choose _ hI))
    have htests : ((faceTestFamily (V := V) s e).card : ℝ) + 1 ≤
        (2 : ℝ) ^ (s * t.choose (k - 1) * n ^ (k - 1)) + 1 := by
      exact_mod_cast Nat.add_le_add_right htestNat 1
    have hexp := SplitSizeBounds.tail_le_ambient_tail
      hE.card_pos (Finset.card_le_card hEΩ) hlarge (θ := θ)
    calc
      _ ≤ 2 * (q : ℝ) *
          ((2 : ℝ) ^ (s * t.choose (k - 1) * n ^ (k - 1)) + 1) *
          Real.exp (-(2 * θ ^ 2 * ρ) * (n : ℝ) ^ k) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left htests (by positivity)
        · exact hexp
        · exact (Real.exp_pos _).le
        · positivity
      _ < 1 := htail

/-- Equitable splitting against every actual face test, with the cutoff
chosen before any finite index type of cardinality at most `t`. -/
theorem exists_cardinal_uniform_equitable_face_split_bound (k q s t : ℕ)
    (hk : 1 ≤ k) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ (I : Type u) [Fintype I] [LinearOrder I],
      Fintype.card I ≤ t → ∀ n : ℕ, N ≤ n →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) ≤ n) →
          ∀ (e : Face k I) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
            ρ * (n : ℝ) ^ k ≤ Ω.card →
            ∃ χ : E → Fin q,
              (∀ c, (cell E χ c).card = equitableTarget E.card q c) ∧
              (∀ c B, FaceTest s e B → B ⊆ Ω →
                |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤
                  ((q : ℝ) + 2) * θ * Ω.card) := by
  obtain ⟨N, hN⟩ :=
    exists_cardinal_uniform_face_split_budget.{u, v} k q s t hk hq hθ hρ
  refine ⟨N, ?_⟩
  intro I _ _ hI n hn V _ hsize e E Ω hEΩ hlarge
  obtain ⟨_hΩ, hround, hfailure⟩ := hN I hI n hn V hsize e E Ω hEΩ hlarge
  obtain ⟨χ, hcells, hcounts⟩ := exists_equitable_split_test_counts E hq
    (fun B : faceTestFamily (V := V) s e => B.val)
    (mul_nonneg hθ.le (Nat.cast_nonneg Ω.card))
    (by simpa only [Fintype.card_coe] using hfailure)
  refine ⟨χ, hcells, ?_⟩
  intro c B hB _hBΩ
  exact (hcounts c ⟨B, (mem_faceTestFamily s e B).mpr hB⟩).trans
    (equitable_count_error_le hround)

end SingletonTransfer.Regularity.RandomSplit
