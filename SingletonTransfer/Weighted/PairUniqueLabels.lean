module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-! Finite clone selection when each pair of labels occurs at most once. -/

@[expose] public section

namespace SingletonTransfer

open Finset

universe u v
variable {B : Type u} {R : Type v} [Fintype R] [DecidableEq R]

theorem exists_clone_with_at_most_one_label
    (L : B × Fin ((Fintype.card R).choose 2+1) → Finset R)
    (hpair : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ 1) (b : B) :
    ∃ c : Fin ((Fintype.card R).choose 2+1), (L (b,c)).card ≤ 1 := by
  classical
  by_contra! hn
  have hsub (c : Fin ((Fintype.card R).choose 2+1)) :
      ∃ s ⊆ L (b,c), s.card = 2 := exists_subset_card_eq (by have hh := hn c; omega)
  choose s hs hc using hsub
  let f (c : Fin ((Fintype.card R).choose 2+1)) : (univ : Finset R).powersetCard 2 :=
    ⟨s c,mem_powersetCard.mpr ⟨subset_univ _,hc c⟩⟩
  have hf : Function.Injective f := by
    intro c d hcd
    by_contra hne
    have hcd' : s c = s d := congrArg Subtype.val hcd
    have hxy : (b,c) ≠ (b,d) := fun h => hne (congrArg Prod.snd h)
    have hle := hpair (b,c) (b,d) hxy
    have hs' : s c ⊆ L (b,c) ∩ L (b,d) := by
      intro a ha
      exact mem_inter.mpr ⟨hs c ha,hs d (hcd' ▸ ha)⟩
    have hh := card_le_card hs'
    rw [hc c] at hh
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe,card_powersetCard,card_univ] at hcard
  omega

theorem exists_clone_with_at_most_one_label_of_card {q : ℕ} (hcard : Fintype.card R = q)
    (L : B × Fin (q.choose 2+1) → Finset R)
    (hpair : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ 1) (b : B) :
    ∃ c : Fin (q.choose 2+1), (L (b,c)).card ≤ 1 := by
  subst q
  exact exists_clone_with_at_most_one_label L hpair b

end SingletonTransfer
