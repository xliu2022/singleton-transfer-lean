module

public import SingletonTransfer.Palette.Basic

/-!
# Ordered pair compatibility

Compatibility means that two colors can be completed in every ordered pair
of distinct positions. Pair coverage only asks for one such placement and
may use colors of an ambient palette outside the given source palette.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k : ℕ} {V : Type u} {U : Type v} {W : Type w}

def Compatible (E : Palette k U) (x y : U) : Prop :=
  ∀ s t : Fin k, s ≠ t → ∃ a ∈ E.tuples, a s = x ∧ a t = y

def CoversPairs (E : Palette k U) (f : V → U) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s t : Fin k,
    s ≠ t ∧ ∃ a ∈ E.tuples, a s = f x ∧ a t = f y

theorem Compatible.symm {E : Palette k U} {x y : U}
    (h : Compatible E x y) : Compatible E y x := by
  intro s t hst
  obtain ⟨a, ha, ht, hs⟩ := h t s hst.symm
  exact ⟨a, ha, hs, ht⟩

theorem compatible_comm (E : Palette k U) (x y : U) :
    Compatible E x y ↔ Compatible E y x := ⟨Compatible.symm, Compatible.symm⟩

theorem Compatible.map {P : Palette k V} {E : Palette k U}
    (f : Hom P E) {x y : V} (h : Compatible P x y) :
    Compatible E (f x) (f y) := by
  intro s t hst
  obtain ⟨a, ha, hs, ht⟩ := h s t hst
  refine ⟨f ∘ a, f.map_tuple a ha, ?_, ?_⟩
  · simp only [Function.comp_apply, hs]
  · simp only [Function.comp_apply, ht]

theorem CoversPairs.map {P : Palette k U} {E : Palette k W}
    (g : Hom P E) {f : V → U} (h : CoversPairs P f) :
    CoversPairs E (g ∘ f) := by
  intro x y hxy
  obtain ⟨s, t, hst, a, ha, hs, ht⟩ := h x y hxy
  refine ⟨s, t, hst, g ∘ a, g.map_tuple a ha, ?_, ?_⟩
  · simp only [Function.comp_apply, hs]
  · simp only [Function.comp_apply, ht]

end SingletonTransfer.Palette
