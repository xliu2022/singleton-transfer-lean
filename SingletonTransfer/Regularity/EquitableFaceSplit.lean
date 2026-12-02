module

public import SingletonTransfer.Regularity.BalancedCellSplit
public import SingletonTransfer.Regularity.FaceTestCount
public import SingletonTransfer.Regularity.SplitSizeBounds

/-!
# Uniform equitable splitting against actual face tests

One class-order cutoff is chosen before the vertex classes, the source and
the ambient polyad. The exponential count of face tests has degree `k-1`,
while the concentration exponent has degree `k`. Exact rebalancing then
gives equitable actual cells and preserves every permitted face test.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators
open FacePartition

universe u v

attribute [local instance] Classical.propDecidable

/-- A uniform cutoff pays for every actual face test and the equitable
rounding cost, independently of the later vertex classes and source. -/
theorem exists_uniform_face_split_budget (k q s : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (hk : 1 ≤ k) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
          ρ * (n : ℝ) ^ k ≤ Ω.card →
          Ω.Nonempty ∧ (q : ℝ) ≤ θ * Ω.card ∧
          (E.Nonempty → 2 * (q : ℝ) * ((faceTestFamily (V := V) s e).card + 1) *
            Real.exp (-2 * (θ * Ω.card) ^ 2 / E.card) < 1) := by
  obtain ⟨N, hN⟩ := SplitSizeBounds.eventually_small_failure
    (C := s * (Fintype.card I).choose (k - 1))
    (a := θ * ρ) (b := 2 * θ ^ 2 * ρ)
    hk hq (mul_pos hθ hρ) (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hθ)) hρ)
  refine ⟨N, ?_⟩
  intro n hn V _ hsize e E Ω hEΩ hlarge
  obtain ⟨hnpos, hround, htail⟩ := hN n hn
  have hΩpos : (0 : ℝ) < Ω.card :=
    (mul_pos hρ (pow_pos (Nat.cast_pos.mpr hnpos) _)).trans_le hlarge
  refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp hΩpos), ?_, ?_⟩
  · have hscale := mul_le_mul_of_nonneg_left hlarge hθ.le
    exact hround.trans (by simpa only [mul_assoc] using hscale)
  · intro hE
    have htests : ((faceTestFamily (V := V) s e).card : ℝ) + 1 ≤
        (2 : ℝ) ^ (s * (Fintype.card I).choose (k - 1) * n ^ (k - 1)) + 1 := by
      exact_mod_cast Nat.add_le_add_right (card_faceTestFamily_le_pow hsize s e) 1
    have hexp := SplitSizeBounds.tail_le_ambient_tail
      hE.card_pos (Finset.card_le_card hEΩ) hlarge (θ := θ)
    calc
      _ ≤ 2 * (q : ℝ) *
          ((2 : ℝ) ^ (s * (Fintype.card I).choose (k - 1) * n ^ (k - 1)) + 1) *
          Real.exp (-(2 * θ ^ 2 * ρ) * (n : ℝ) ^ k) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left htests (by positivity)
        · exact hexp
        · exact (Real.exp_pos _).le
        · positivity
      _ < 1 := htail

/-- Large actual ambient polyads admit equitable colour cells controlling
all prescribed face tests. The cutoff precedes all vertex classes and sets. -/
theorem exists_equitable_face_split_bound (k q s : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (hk : 1 ≤ k) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
          ρ * (n : ℝ) ^ k ≤ Ω.card →
          ∃ χ : E → Fin q,
            (∀ c, (cell E χ c).card = equitableTarget E.card q c) ∧
            (∀ c B, FaceTest s e B → B ⊆ Ω →
              |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤
                ((q : ℝ) + 2) * θ * Ω.card) := by
  obtain ⟨N, hN⟩ := exists_uniform_face_split_budget.{u, v} k q s I hk hq hθ hρ
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e E Ω hEΩ hlarge
  obtain ⟨_hΩ, hround, hfailure⟩ := hN n hn V hsize e E Ω hEΩ hlarge
  obtain ⟨χ, hcells, hcounts⟩ := exists_equitable_split_test_counts E hq
    (fun B : faceTestFamily (V := V) s e => B.val)
    (mul_nonneg hθ.le (Nat.cast_nonneg Ω.card))
    (by simpa only [Fintype.card_coe] using hfailure)
  refine ⟨χ, hcells, ?_⟩
  intro c B hB _hBΩ
  exact (hcounts c ⟨B, (mem_faceTestFamily s e B).mpr hB⟩).trans
    (equitable_count_error_le hround)

/-- The same uniform cutoff gives exact equitable cells and simultaneous
regularity at density `d/q`, with a displayed total error budget. -/
theorem exists_equitable_regular_face_split_bound (k q s : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (hk : 1 ≤ k) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
          ρ * (n : ℝ) ^ k ≤ Ω.card →
          ∀ (d δ γ : ℝ), RegularOn E Ω (FaceTest s e) d δ →
            d ∈ Set.Icc 0 1 → 0 ≤ δ → 0 < γ →
            ((q : ℝ) + 2) * θ + δ / q ≤ γ ^ 2 →
            ∃ χ : E → Fin q,
              (∀ c, (cell E χ c).card = equitableTarget E.card q c) ∧
              (∀ c B, FaceTest s e B → B ⊆ Ω →
                |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤
                  ((q : ℝ) + 2) * θ * Ω.card) ∧
              (∀ c, RegularOn (cell E χ c) Ω (FaceTest s e) (d / q) γ) := by
  obtain ⟨N, hN⟩ := exists_uniform_face_split_budget.{u, v} k q s I hk hq hθ hρ
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e E Ω hEΩ hlarge d δ γ hreg hd hδ hγ hbudget
  obtain ⟨hΩ, hround, hfailure⟩ := hN n hn V hsize e E Ω hEΩ hlarge
  obtain ⟨χ, hcells, hcounts, hregular⟩ := exists_equitable_split_regularOn
    (faceTestFamily (V := V) s e) hq hreg hd hδ hθ.le hΩ hγ hround hbudget
    (fun B hB _ => (mem_faceTestFamily s e B).mpr hB) hfailure
  refine ⟨χ, hcells, ?_, hregular⟩
  intro c B hB _hBΩ
  exact hcounts c B ((mem_faceTestFamily s e B).mpr hB)

end SingletonTransfer.Regularity.RandomSplit
