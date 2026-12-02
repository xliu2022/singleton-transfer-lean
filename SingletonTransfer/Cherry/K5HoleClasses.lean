module

public import SingletonTransfer.Cherry.K5HoleTransitivity

/-!
# At most two intersection classes of wide holes

The error bound is chosen before the number of holes, the requested index
set size, and the finite probability space. The conclusion supplies actual
two-valued labels whose equality is exactly intersection on the selected set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset WeightedKernel Palette

universe u v w
attribute [local instance] Classical.propDecidable

theorem two_labels_of_equivalence {α : Type w} (R : α → α → Prop)
    (hR : Equivalence R)
    (hthree : ∀ a b c, R a b ∨ R a c ∨ R b c) :
    ∃ colour : α → Fin 2, ∀ a b, colour a = colour b ↔ R a b := by
  classical
  by_cases hn : Nonempty α
  · let a₀ : α := Classical.choice hn
    by_cases hall : ∀ b, R a₀ b
    · refine ⟨fun _ => 0, ?_⟩
      intro a b
      exact ⟨fun _ => hR.trans (hR.symm (hall a)) (hall b), fun _ => rfl⟩
    · push Not at hall
      obtain ⟨b₀, hb₀⟩ := hall
      have hcover (a : α) : R a₀ a ∨ R b₀ a := by
        rcases hthree a₀ b₀ a with h | h | h
        · exact (hb₀ h).elim
        · exact Or.inl h
        · exact Or.inr h
      let colour : α → Fin 2 := fun a => if R a₀ a then 0 else 1
      refine ⟨colour, ?_⟩
      intro a b
      constructor
      · intro he
        by_cases ha : R a₀ a <;> by_cases hb : R a₀ b
        · exact hR.trans (hR.symm ha) hb
        · simp [colour, ha, hb] at he
        · simp [colour, ha, hb] at he
        · exact hR.trans (hR.symm ((hcover a).resolve_left ha))
            ((hcover b).resolve_left hb)
      · intro hab
        have hm : R a₀ a ↔ R a₀ b :=
          ⟨fun ha => hR.trans ha hab, fun hb => hR.trans hb (hR.symm hab)⟩
        simp only [colour, hm]
  · let : IsEmpty α := ⟨fun a => hn ⟨a⟩⟩
    exact ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩

theorem exists_two_hole_classes {ε : ℝ} (hε : 0 < ε) :
    ∃ error : ℝ, 0 < error ∧ ∀ r t : ℕ, ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ : Fin r → PairSet I X),
          N ≤ J.card → A.Wicked μ ε →
          (∀ a, A.Hole μ J (Φ a) error (1 / 3 + ε)) →
          ∃ K : Finset I, K ⊆ J ∧ t ≤ K.card ∧
            ∃ colour : Fin r → Fin 2, ∀ a b,
              (colour a = colour b ↔ Intersects μ K (Φ a) (Φ b) ε) ∧
              (colour a ≠ colour b ↔ DisjointAt μ K (Φ a) (Φ b) ε) := by
  obtain ⟨error, he, ht⟩ := exists_hole_transitivity.{u, v} hε
  refine ⟨error, he, ?_⟩
  intro r t
  obtain ⟨M, hM⟩ := ht 2
  obtain ⟨N, hN⟩ := exists_homogeneous_hole_pairs.{u, v} r (max 2 (max t M))
  refine ⟨N, ?_⟩
  intro I instOrder X instFinite A μ hμ J Φ hJ hwicked hholes
  obtain ⟨K, hKJ, hKcard, hhom⟩ := hN I X μ ε Φ J hJ
  have hKtwo : 2 ≤ K.card := by rw [hKcard]; omega
  have hKt : t ≤ K.card := by rw [hKcard]; omega
  have hKM : M ≤ K.card := by rw [hKcard]; omega
  have hwide (a : Fin r) : HasWidth μ K (Φ a) (1 / 3 + ε) :=
    (hholes a).1.restrict hKJ
  let R : Fin r → Fin r → Prop := fun a b => Intersects μ K (Φ a) (Φ b) ε
  have hrefl (a : Fin r) : R a a := (hwide a).intersects_self
  have hsymm {a b : Fin r} (h : R a b) : R b a := h.symm
  have htrans {a b c : Fin r} (hab : R a b) (hbc : R b c) : R a c := by
    rcases hhom a c with hac | hd
    · exact hac
    · obtain ⟨L, hLK, hLcard, hL⟩ := hM I X A μ hμ K (Φ a) (Φ b) (Φ c)
        hKM hwicked ((hholes a).restrict hKJ) ((hholes b).restrict hKJ)
        ((hholes c).restrict hKJ) hab hbc
      exact (intersects_or_disjoint_exclusive (by omega : 2 ≤ L.card)
        hL (hd.restrict hLK)).elim
  have hthree (a b c : Fin r) : R a b ∨ R a c ∨ R b c :=
    three_wide_holes_have_intersecting_pair hμ hKtwo (hwide a) (hwide b) (hwide c)
      (hhom a b) (hhom a c) (hhom b c)
  obtain ⟨colour, hcolour⟩ := two_labels_of_equivalence R ⟨hrefl, hsymm, htrans⟩ hthree
  refine ⟨K, hKJ, hKt, colour, ?_⟩
  intro a b
  refine ⟨hcolour a b, ?_⟩
  constructor
  · intro hne
    rcases hhom a b with hi | hd
    · exact (hne ((hcolour a b).mpr hi)).elim
    · exact hd
  · intro hd heq
    exact intersects_or_disjoint_exclusive hKtwo ((hcolour a b).mp heq) hd

end SingletonTransfer.Cherry.PairSystem
