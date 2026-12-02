module

public import SingletonTransfer.Regularity.FaceRegularityStep
public import Mathlib.Data.Fintype.Powerset

/-!
# Finite families of actual face tests

The witness codes count all possible shared-face tests. Restricting their
unions to an actual ambient polyad and adjoining the whole ambient set gives
a finite test family suitable for random splitting, including a size test.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {V : I → Type v} [∀ i, Fintype (V i)]

/-- Bounded cluster orders bound every actual local assignment space. -/
theorem card_le_pow {n : ℕ} (hsize : ∀ i, Fintype.card (V i) ≤ n) (X : Finset I) :
    Fintype.card (LocalVertices V X) ≤ n ^ X.card := by
  rw [LocalVertices.card]
  calc
    _ ≤ ∏ _i : X, n := Finset.prod_le_prod (fun i _ => hsize i.val)
    _ = _ := by simp

/-- Equal cluster orders give the exact number of crossing assignments. -/
theorem card_eq_pow {n : ℕ} (hsize : ∀ i, Fintype.card (V i) = n) (X : Finset I) :
    Fintype.card (LocalVertices V X) = n ^ X.card := by
  rw [LocalVertices.card]
  simp only [hsize, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end LocalVertices

namespace FacePartition

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]

/-- All actual unions of the requested number of shared-face tests. -/
def faceTestFamily (q : ℕ) (e : Face k I) : Finset (Finset (LocalVertices V e.val)) :=
  Finset.univ.image fun S : ∀ X : Face (k - 1) I,
    Fin q → Finset (LocalVertices V X.val) => witnessUnion S e

@[simp] theorem mem_faceTestFamily (q : ℕ) (e : Face k I)
    (B : Finset (LocalVertices V e.val)) :
    B ∈ faceTestFamily q e ↔ FaceTest q e B := by
  simp only [faceTestFamily, Finset.mem_image, Finset.mem_univ, true_and, FaceTest]

omit [LinearOrder I] in
/-- The full witness-code count, retaining redundant and repeated tests. -/
theorem card_faceTestCodes (q : ℕ) :
    Fintype.card (∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val)) =
      2 ^ (q * ∑ X : Face (k - 1) I, Fintype.card (LocalVertices V X.val)) := by
  calc
    _ = ∏ X : Face (k - 1) I, (2 ^ Fintype.card (LocalVertices V X.val)) ^ q := by
      simp only [Fintype.card_pi, Fintype.card_finset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    _ = 2 ^ (∑ X : Face (k - 1) I, Fintype.card (LocalVertices V X.val) * q) := by
      simp only [← pow_mul]
      exact Finset.prod_pow_eq_pow_sum _ _ _
    _ = _ := by rw [← Finset.sum_mul, Nat.mul_comm]

theorem card_faceTestFamily_le (q : ℕ) (e : Face k I) :
    (faceTestFamily (V := V) q e).card ≤
      2 ^ (q * ∑ X : Face (k - 1) I, Fintype.card (LocalVertices V X.val)) := by
  calc
    _ ≤ Fintype.card (∀ X : Face (k - 1) I,
        Fin q → Finset (LocalVertices V X.val)) := Finset.card_image_le.trans_eq (by simp)
    _ = _ := card_faceTestCodes q

/-- A class-order bound gives the required exponent of one lower degree. -/
theorem card_faceTestFamily_le_pow {n : ℕ}
    (hsize : ∀ i, Fintype.card (V i) ≤ n) (q : ℕ) (e : Face k I) :
    (faceTestFamily (V := V) q e).card ≤
      2 ^ (q * (Fintype.card I).choose (k - 1) * n ^ (k - 1)) := by
  refine (card_faceTestFamily_le q e).trans ?_
  apply Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
  calc
    _ ≤ q * ∑ _X : Face (k - 1) I, n ^ (k - 1) :=
      Nat.mul_le_mul_left q (Finset.sum_le_sum fun X _ => by
        simpa only [X.property] using LocalVertices.card_le_pow hsize X.val)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Face.card, Nat.cast_id, Nat.mul_assoc]

/-- Ambient-restricted tests, with the ambient itself included to control
the sizes of the random colour classes. -/
def splittingTestFamily (q : ℕ) (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) : Finset (Finset (LocalVertices V e.val)) :=
  insert Ω ((faceTestFamily q e).image fun B => B ∩ Ω)

theorem ambient_mem_splittingTestFamily (q : ℕ) (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) : Ω ∈ splittingTestFamily q e Ω := by
  exact Finset.mem_insert_self _ _

theorem mem_splittingTestFamily_of_faceTest {q : ℕ} {e : Face k I}
    {Ω B : Finset (LocalVertices V e.val)} (hB : FaceTest q e B) (hBΩ : B ⊆ Ω) :
    B ∈ splittingTestFamily q e Ω := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨B, (mem_faceTestFamily q e B).mpr hB,
    Finset.inter_eq_left.mpr hBΩ⟩

theorem splittingTestFamily_subset_ambient {q : ℕ} {e : Face k I}
    {Ω B : Finset (LocalVertices V e.val)} (hB : B ∈ splittingTestFamily q e Ω) :
    B ⊆ Ω := by
  rcases Finset.mem_insert.mp hB with rfl | hB
  · exact Finset.Subset.refl _
  · obtain ⟨C, _hC, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.inter_subset_right

theorem card_splittingTestFamily_le {n : ℕ}
    (hsize : ∀ i, Fintype.card (V i) ≤ n) (q : ℕ) (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) :
    (splittingTestFamily q e Ω).card ≤
      2 ^ (q * (Fintype.card I).choose (k - 1) * n ^ (k - 1)) + 1 := by
  calc
    _ ≤ ((faceTestFamily (V := V) q e).image fun B => B ∩ Ω).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (faceTestFamily (V := V) q e).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ _ := Nat.add_le_add_right (card_faceTestFamily_le_pow hsize q e) 1

end FacePartition

end SingletonTransfer.Regularity
