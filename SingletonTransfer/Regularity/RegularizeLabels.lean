module

public import SingletonTransfer.Regularity.UniformCells

/-!
# Recolouring exceptional actual profile cells

Keep every colour on a profile where all colours are regular. On any
remaining profile, replace all colours by one chosen default. Every new
colour cell is then regular at its actual density. The number of changes
is bounded by the sum of the actual per-colour exceptional assignment
counts; no equal-volume or prescribed-density assertion is used.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RegularLabels

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {C : Type w} [Fintype X]

/-- Every original colour is regular on this actual profile cell. -/
def GoodProfile (p : X → A) (f : X → C) (test : Finset X → Prop)
    (δ : ℝ) (a : A) : Prop :=
  ∀ c, RegularOn (labelCell f c) (labelCell p a) test
    (relativeDensity (labelCell f c) (labelCell p a)) δ

/-- Only exceptional profiles are made monochromatic. -/
def repair (p : X → A) (f : X → C) (c₀ : C) (test : Finset X → Prop)
    (δ : ℝ) (x : X) : C :=
  if GoodProfile p f test δ (p x) then f x else c₀

theorem repair_eq_of_good (p : X → A) (f : X → C) (c₀ : C)
    (test : Finset X → Prop) (δ : ℝ) {a : A}
    (ha : GoodProfile p f test δ a) {x : X} (hx : x ∈ labelCell p a) :
    repair p f c₀ test δ x = f x := by
  simp only [repair, (mem_labelCell p a x).mp hx, ha, ite_true]

theorem repair_eq_of_bad (p : X → A) (f : X → C) (c₀ : C)
    (test : Finset X → Prop) (δ : ℝ) {a : A}
    (ha : ¬ GoodProfile p f test δ a) {x : X} (hx : x ∈ labelCell p a) :
    repair p f c₀ test δ x = c₀ := by
  simp only [repair, (mem_labelCell p a x).mp hx, ha, ite_false]

/-- Agreement on an ambient set preserves all relative densities within it. -/
theorem relativeDensity_eq_of_agree {f g : X → C} {Ω : Finset X}
    (hfg : ∀ x ∈ Ω, f x = g x) (c : C) {B : Finset X} (hB : B ⊆ Ω) :
    relativeDensity (labelCell f c) B = relativeDensity (labelCell g c) B := by
  have hcell : labelCell f c ∩ B = labelCell g c ∩ B := by
    ext x
    by_cases hx : x ∈ B
    · simp only [Finset.mem_inter, mem_labelCell, hx, and_true, hfg x (hB hx)]
    · simp only [Finset.mem_inter, hx, and_false]
  rw [relativeDensity, relativeDensity, hcell]

/-- Agreement on a profile preserves regularity at its actual density. -/
theorem regularOn_of_agree {f g : X → C} {Ω : Finset X}
    (hfg : ∀ x ∈ Ω, f x = g x) (c : C) (test : Finset X → Prop) (δ : ℝ)
    (hreg : RegularOn (labelCell g c) Ω test
      (relativeDensity (labelCell g c) Ω) δ) :
    RegularOn (labelCell f c) Ω test (relativeDensity (labelCell f c) Ω) δ := by
  intro B htest hB hlarge
  rw [relativeDensity_eq_of_agree hfg c hB,
    relativeDensity_eq_of_agree hfg c (Finset.Subset.refl Ω)]
  exact hreg B htest hB hlarge

/-- A constant colour map has either the whole ambient colour cell or none. -/
theorem labelCell_inter_of_constant (f : X → C) (c₀ : C) {Ω : Finset X}
    (hf : ∀ x ∈ Ω, f x = c₀) (c : C) :
    labelCell f c ∩ Ω = if c₀ = c then Ω else ∅ := by
  ext x
  by_cases hx : x ∈ Ω
  · simp only [Finset.mem_inter, mem_labelCell, hf x hx, hx, and_true]
    by_cases hc : c₀ = c <;> simp [hc, hx]
  · by_cases hc : c₀ = c <;> simp [hc, hx]

/-- A monochromatic profile is regular, including when it is empty. -/
theorem regularOn_of_constant (f : X → C) (c₀ : C) {Ω : Finset X}
    (hf : ∀ x ∈ Ω, f x = c₀) (c : C) (test : Finset X → Prop)
    {δ : ℝ} (hδ : 0 < δ) :
    RegularOn (labelCell f c) Ω test (relativeDensity (labelCell f c) Ω) δ := by
  intro B _ hB hlarge
  have hfB : ∀ x ∈ B, f x = c₀ := fun x hx => hf x (hB hx)
  by_cases hΩ : Ω.Nonempty
  · have hΩpos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
    have hBpos : (0 : ℝ) < B.card := (mul_pos hδ hΩpos).trans_le hlarge
    have hΩne : (Ω.card : ℝ) ≠ 0 := ne_of_gt hΩpos
    have hBne : (B.card : ℝ) ≠ 0 := ne_of_gt hBpos
    simp only [relativeDensity, labelCell_inter_of_constant f c₀ hf c,
      labelCell_inter_of_constant f c₀ hfB c]
    by_cases hc : c₀ = c
    · simp only [hc, ite_true, div_self hΩne, div_self hBne, sub_self, abs_zero]
      exact hδ.le
    · simp only [hc, ite_false, Finset.card_empty, Nat.cast_zero, zero_div,
        sub_self, abs_zero]
      exact hδ.le
  · have hΩempty : Ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΩ
    have hBempty : B = ∅ := Finset.subset_empty.mp (hΩempty ▸ hB)
    simp only [hΩempty, hBempty, relativeDensity_empty, sub_self, abs_zero]
    exact hδ.le

/-- Every colour of the repaired map is regular on every original profile. -/
theorem regularOn_repair (p : X → A) (f : X → C) (c₀ : C)
    (test : Finset X → Prop) {δ : ℝ} (hδ : 0 < δ) (a : A) (c : C) :
    RegularOn (labelCell (repair p f c₀ test δ) c) (labelCell p a) test
      (relativeDensity (labelCell (repair p f c₀ test δ) c) (labelCell p a)) δ := by
  by_cases ha : GoodProfile p f test δ a
  · apply regularOn_of_agree (fun x hx => repair_eq_of_good p f c₀ test δ ha hx)
      c test δ
    exact ha c
  · exact regularOn_of_constant _ c₀
      (fun x hx => repair_eq_of_bad p f c₀ test δ ha hx) c test hδ

/-- Assignments lying in profiles irregular for one specified old colour. -/
def badAssignments (p : X → A) (f : X → C) (test : Finset X → Prop)
    (δ : ℝ) (c : C) : Finset X :=
  Finset.univ.filter fun x => ¬ RegularOn (labelCell f c) (labelCell p (p x)) test
    (relativeDensity (labelCell f c) (labelCell p (p x))) δ

/-- The actual assignments whose colours were changed. -/
def changedAssignments (p : X → A) (f : X → C) (c₀ : C)
    (test : Finset X → Prop) (δ : ℝ) : Finset X :=
  Finset.univ.filter fun x => repair p f c₀ test δ x ≠ f x

variable [Fintype C]

/-- Every changed point lies in some original per-colour exceptional set. -/
theorem changedAssignments_subset (p : X → A) (f : X → C) (c₀ : C)
    (test : Finset X → Prop) (δ : ℝ) :
    changedAssignments p f c₀ test δ ⊆
      Finset.univ.biUnion (badAssignments p f test δ) := by
  intro x hx
  have hchanged := (Finset.mem_filter.mp hx).2
  have hbad : ¬ GoodProfile p f test δ (p x) := by
    intro hgood
    exact hchanged (by simp only [repair, hgood, ite_true])
  obtain ⟨c, hc⟩ := not_forall.mp hbad
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩

/-- Recolouring cost is bounded by actual exceptional assignment counts. -/
theorem card_changedAssignments_le (p : X → A) (f : X → C) (c₀ : C)
    (test : Finset X → Prop) (δ : ℝ) :
    (changedAssignments p f c₀ test δ).card ≤
      ∑ c, (badAssignments p f test δ c).card :=
  (Finset.card_le_card (changedAssignments_subset p f c₀ test δ)).trans
    Finset.card_biUnion_le

theorem cast_card_changedAssignments_le (p : X → A) (f : X → C) (c₀ : C)
    (test : Finset X → Prop) (δ : ℝ) :
    ((changedAssignments p f c₀ test δ).card : ℝ) ≤
      ∑ c, ((badAssignments p f test δ c).card : ℝ) := by
  exact_mod_cast card_changedAssignments_le p f c₀ test δ

end SingletonTransfer.Regularity.RegularLabels
