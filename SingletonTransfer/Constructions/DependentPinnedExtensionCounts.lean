module

public import SingletonTransfer.Constructions.PinnedExtensionCounts
public import Mathlib.Combinatorics.Pigeonhole

/-! # Fixed-core extension counts with different auxiliary vertex sets -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Finset

universe u v w z

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [Nonempty I]
  {B : Type v} [Fintype B] [DecidableEq B]
  {U : I → Type w} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {Host : Type z} [Fintype Host] [DecidableEq Host]

/-- First choose a common realization on a positive fraction of core maps,
then count its disjoint extension fibers. Auxiliary domains may depend on it. -/
theorem exists_many_dependent_fixed_core_extensions
    (F : ∀ i, KGraph k (B ⊕ U i)) (G : KGraph k Host)
    (A : Finset (B → Host)) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hlocal : ∀ a ∈ A, ∃ i : I, ∃ D : Finset (Embedding (F i) G),
      c i ≤ (D.card : ℝ) ∧ ∀ e ∈ D, ∀ b, e (Sum.inl b) = a b) :
    ∃ i : I, (A.card : ℝ) * c i / Fintype.card I ≤
      ((embeddingFunctions (F i) G).card : ℝ) := by
  choose p D hD hcore using fun a : A => hlocal a.val a.property
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i, hi⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card
    (M := ℝ) p (b := (A.card : ℝ) / Fintype.card I) (by
      simp only [nsmul_eq_mul, Fintype.card_coe]
      rw [mul_div_cancel₀ _ (ne_of_gt hI)])
  let S : Finset A := univ.filter fun a => p a = i
  let A' : Finset (B → Host) := S.image Subtype.val
  have hcard : A'.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hmajor : (A.card : ℝ) / Fintype.card I ≤ A'.card := by
    rw [hcard]
    exact hi
  have hlocal' : ∀ a ∈ A', ∃ D : Finset (Embedding (F i) G),
      c i ≤ (D.card : ℝ) ∧ ∀ e ∈ D, ∀ b, e (Sum.inl b) = a b := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    have he : p b = i := (mem_filter.mp hb).2
    have h : ∃ D : Finset (Embedding (F (p b)) G),
        c (p b) ≤ (D.card : ℝ) ∧ ∀ e ∈ D, ∀ v, e (Sum.inl v) = b.val v :=
      ⟨D b, hD b, hcore b⟩
    cases he
    exact h
  obtain ⟨_, hcount⟩ := exists_many_fixed_core_extensions
    (fun _ : Unit => F i) G A'
    (fun a ha => ⟨(), hlocal' a ha⟩)
  have hcount' : (A'.card : ℝ) * c i ≤ ((embeddingFunctions (F i) G).card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, div_one] using hcount
  refine ⟨i, ?_⟩
  calc
    (A.card : ℝ) * c i / Fintype.card I =
        ((A.card : ℝ) / Fintype.card I) * c i := by ring
    _ ≤ (A'.card : ℝ) * c i := mul_le_mul_of_nonneg_right hmajor (hc i)
    _ ≤ _ := hcount'

/-- The manuscript's exact normalized coefficient, with the exponent equal
to the order of the selected realization and no common-order hypothesis. -/
theorem exists_positive_dependent_realization
    (F : ∀ i, KGraph k (B ⊕ U i)) (G : KGraph k Host)
    (A : Finset (B → Host)) {a c : ℝ} (hc : 0 ≤ c)
    (hA : a * (Fintype.card Host : ℝ) ^ Fintype.card B ≤ A.card)
    (hlocal : ∀ f ∈ A, ∃ i : I, ∃ D : Finset (Embedding (F i) G),
      c * (Fintype.card Host : ℝ) ^ Fintype.card (U i) ≤ (D.card : ℝ) ∧
        ∀ e ∈ D, ∀ b, e (Sum.inl b) = f b) :
    ∃ i : I, (a * c / Fintype.card I) *
      (Fintype.card Host : ℝ) ^ Fintype.card (B ⊕ U i) ≤
        ((embeddingFunctions (F i) G).card : ℝ) := by
  obtain ⟨i, hi⟩ := exists_many_dependent_fixed_core_extensions F G A
    (fun i => c * (Fintype.card Host : ℝ) ^ Fintype.card (U i))
    (fun _ => mul_nonneg hc (by positivity)) hlocal
  refine ⟨i, ?_⟩
  have hI : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  calc
    (a * c / Fintype.card I) *
        (Fintype.card Host : ℝ) ^ Fintype.card (B ⊕ U i) =
      (a * (Fintype.card Host : ℝ) ^ Fintype.card B) *
        (c * (Fintype.card Host : ℝ) ^ Fintype.card (U i)) / Fintype.card I := by
          rw [Fintype.card_sum, pow_add]
          ring
    _ ≤ (A.card : ℝ) *
        (c * (Fintype.card Host : ℝ) ^ Fintype.card (U i)) / Fintype.card I :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (mul_nonneg hc (by positivity))) hI
    _ ≤ _ := hi

end SingletonTransfer.KGraph
