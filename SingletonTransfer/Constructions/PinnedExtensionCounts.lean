module

public import SingletonTransfer.Theorems.DenseCopies
public import Mathlib.Data.Fintype.Card

/-! # Summing distinct fixed-core extensions and choosing one actual realization -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Finset
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

theorem Embedding.toFun_injective {k : ℕ} {A : Type u} {V : Type v}
    [DecidableEq A] [DecidableEq V] {F : KGraph k A} {G : KGraph k V} :
    Function.Injective (fun f : Embedding F G => f.toFun) := by
  intro f g h
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases f with
      | mk f hf =>
        cases g with
        | mk g hg =>
          change f = g at h
          subst g
          rfl

variable {k : ℕ} {I : Type u} [Fintype I] [Nonempty I]
  {B : Type v} [Fintype B] [DecidableEq B]
  {U : Type w} [Fintype U] [DecidableEq U]
  {Host : Type z} [Fintype Host] [DecidableEq Host]

theorem exists_many_fixed_core_extensions
    (F : I → KGraph k (B ⊕ U)) (G : KGraph k Host)
    (A : Finset (B → Host)) {c : ℝ}
    (hlocal : ∀ a ∈ A, ∃ i : I, ∃ D : Finset (Embedding (F i) G),
      c ≤ (D.card : ℝ) ∧ ∀ e ∈ D, ∀ b, e (Sum.inl b) = a b) :
    ∃ i : I, (A.card : ℝ) * c / Fintype.card I ≤
      ((embeddingFunctions (F i) G).card : ℝ) := by
  classical
  choose p D hD hcore using fun a : A => hlocal a.val a.property
  let E (a : A) : Finset ((B ⊕ U) → Host) := (D a).image (fun e => e.toFun)
  have hcard (a : A) : (E a).card = (D a).card :=
    card_image_of_injective _ Embedding.toFun_injective
  have hmem (a : A) (e : (B ⊕ U) → Host) (he : e ∈ E a) :
      e ∈ embeddingFunctions (F (p a)) G := by
    obtain ⟨f, _, rfl⟩ := mem_image.mp he
    exact f.mem_embeddingFunctions
  have hfix (a : A) (e : (B ⊕ U) → Host) (he : e ∈ E a) (b : B) :
      e (Sum.inl b) = a.val b := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    exact hcore a f hf b
  let toAll : (Σ a : A, E a) → Σ i : I, embeddingFunctions (F i) G :=
    fun x => ⟨p x.1, ⟨x.2.val, hmem x.1 x.2.val x.2.property⟩⟩
  have hinj : Function.Injective toAll := by
    intro x y hxy
    have he : x.2.val = y.2.val :=
      congrArg (fun z : Σ i : I, embeddingFunctions (F i) G => z.2.val) hxy
    have ha : x.1 = y.1 := by
      apply Subtype.ext
      funext b
      exact (hfix x.1 x.2.val x.2.property b).symm.trans
        ((congrFun he (Sum.inl b)).trans (hfix y.1 y.2.val y.2.property b))
    cases x with
    | mk a x =>
      cases y with
      | mk b y =>
        change a = b at ha
        subst b
        have h : x = y := Subtype.ext he
        rw [h]
  have hcount := Fintype.card_le_of_injective toAll hinj
  simp only [Fintype.card_sigma, Fintype.card_coe] at hcount
  have htotal : (A.card : ℝ) * c ≤ ∑ i : I, ((embeddingFunctions (F i) G).card : ℝ) := by
    have hsum := sum_le_sum (fun a (_ : a ∈ (univ : Finset A)) => hD a)
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
    have hcountR : (∑ a : A, ((E a).card : ℝ)) ≤
        ∑ i : I, ((embeddingFunctions (F i) G).card : ℝ) := by exact_mod_cast hcount
    simp only [hcard] at hcountR
    exact hsum.trans hcountR
  by_contra h
  push Not at h
  have hstrict := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset I).Nonempty)
    (fun i (_ : i ∈ (univ : Finset I)) => h i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hstrict
  have hI : (Fintype.card I : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [mul_div_cancel₀ _ hI] at hstrict
  exact (not_lt_of_ge htotal) hstrict

end SingletonTransfer.KGraph
