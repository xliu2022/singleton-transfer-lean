module

public import SingletonTransfer.Cherry.K5LinkHoles
public import SingletonTransfer.Ramsey.FiniteSubset

/-! Actual mixed completion sets and ordered-tuple Ramsey tools. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open Finset

universe u v w
attribute [local instance] Classical.propDecidable

namespace Ramsey

theorem exists_mono_ordered_tuples (r t : ℕ) (κ : Type v) [Fintype κ] [Nonempty κ] :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (J : Finset I), N ≤ J.card →
      ∀ C : (Fin r ↪o I) → κ, ∃ K : Finset I, K ⊆ J ∧ K.card = t ∧
        ∃ c : κ, ∀ f : Fin r ↪o I, (∀ a, f a ∈ K) → C f = c := by
  obtain ⟨N, hN⟩ := exists_mono_subset r t κ
  refine ⟨N, ?_⟩
  intro I instOrder J hJ C
  obtain ⟨K, hK, hcK, c, hc⟩ := hN I J hJ
    (fun e => C (e.val.orderEmbOfFin e.property))
  refine ⟨K, hK, hcK, c, ?_⟩
  intro f hf
  let e : Face r I := ⟨univ.map f.toEmbedding, by simp⟩
  have he : e.val ⊆ K := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact hf a
  have henum : e.val.orderEmbOfFin e.property = f := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro a
    exact mem_map.mpr ⟨a, mem_univ a, rfl⟩
  simpa only [henum] using hc e he

theorem exists_ordered_blocks (r n : ℕ) (I : Type u) [LinearOrder I]
    (J : Finset I) (hJ : r * n ≤ J.card) :
    ∃ B : Fin r → Finset I, (∀ a, B a ⊆ J) ∧ (∀ a, (B a).card = n) ∧
      ∀ a b, a < b → ∀ i ∈ B a, ∀ j ∈ B b, i < j := by
  let g : Fin (r * n) ↪o I := (Fin.castLEOrderEmb hJ).trans (J.orderEmbOfFin rfl)
  let block (a : Fin r) : Fin n ↪ Fin (r * n) :=
    ⟨fun i => ⟨a.val * n + i.val, by
      have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a.isLt)
      simp only [Nat.succ_mul] at h
      omega⟩, by
      intro i j hij
      apply Fin.ext
      have h := congrArg Fin.val hij
      dsimp at h
      omega⟩
  let e (a : Fin r) := (block a).trans g.toEmbedding
  refine ⟨fun a => univ.map (e a), ?_, ?_, ?_⟩
  · intro a x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact J.orderEmbOfFin_mem rfl (Fin.castLE hJ (block a i))
  · intro a
    simp only [card_map, card_univ, Fintype.card_fin]
  · intro a b hab i hi j hj
    obtain ⟨i', _, rfl⟩ := mem_map.mp hi
    obtain ⟨j', _, rfl⟩ := mem_map.mp hj
    apply g.strictMono
    change a.val * n + i'.val < b.val * n + j'.val
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hab)
    simp only [Nat.succ_mul] at h
    omega

end Ramsey

namespace Cherry.PairSystem

open WeightedKernel K5Averaging Palette

variable {I : Type u} {X : Type v} [Fintype X]

def neighbourhood (A : PairSystem I X) (i j k : I) (a b : X) : Finset X :=
  univ.filter (A.Edge i j k a b)

@[simp] theorem mem_neighbourhood (A : PairSystem I X) (i j k : I) (a b c : X) :
    c ∈ A.neighbourhood i j k a b ↔ A.Edge i j k a b c := by
  simp only [neighbourhood, mem_filter, mem_univ, true_and]

theorem mass_neighbourhood (A : PairSystem I X) (μ : X → ℝ) (i j k : I) (a b : X) :
    mass μ (A.neighbourhood i j k a b) = event μ (A.Edge i j k a b) :=
  (event_eq_mass _ _).symm

def leftMixedMass (A : PairSystem I X) (μ : X → ℝ) (Q R : I → I → X)
    (i j k l : I) : ℝ :=
  A.tripleMass μ j k l
    (A.neighbourhood i j k (Q i j) (R i k))
    (A.neighbourhood i j l (Q i j) (R i l))
    (A.neighbourhood i k l (Q i k) (R i l))

def middleMixedMass (A : PairSystem I X) (μ : X → ℝ) (Q S : I → I → X)
    (i x j y k : I) : ℝ :=
  A.tripleMass μ i j k
    (A.neighbourhood x i j (Q i x) (S x j))
    (A.neighbourhood x i k (Q i x) (S x k))
    (A.neighbourhood y j k (Q j y) (S y k))

def fourEmbedding [LinearOrder I] (i j k l : I)
    (hij : i < j) (hjk : j < k) (hkl : k < l) : Fin 4 ↪o I :=
  OrderEmbedding.ofStrictMono ![i, j, k, l] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> norm_num at hab
    all_goals first | exact hij | exact hjk | exact hkl | exact hij.trans hjk |
      exact hjk.trans hkl | exact (hij.trans hjk).trans hkl)

def fiveEmbedding [LinearOrder I] (i j k l m : I)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m) : Fin 5 ↪o I :=
  OrderEmbedding.ofStrictMono ![i, j, k, l, m] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> norm_num at hab
    all_goals first | exact hij | exact hjk | exact hkl | exact hlm |
      exact hij.trans hjk | exact hjk.trans hkl | exact hkl.trans hlm |
      exact (hij.trans hjk).trans hkl | exact (hjk.trans hkl).trans hlm |
      exact ((hij.trans hjk).trans hkl).trans hlm)

end Cherry.PairSystem
end SingletonTransfer
