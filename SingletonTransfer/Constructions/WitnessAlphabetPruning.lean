module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

/-! # Retaining exactly the symbols used by finitely many local witnesses -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WitnessAlphabet

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} {W : Type v} [Fintype W] {C : J → Type w}
  [∀ j, Nonempty (C j)]

def usedSymbols (active : J → W → Prop) (p : W → ∀ j, C j) (j : J) : Finset (C j) := by
  classical
  exact (Finset.univ.filter (active j)).image (fun w => p w j)

def retainedSymbols (active : J → W → Prop) (p : W → ∀ j, C j) (j : J) : Finset (C j) := by
  classical
  exact if (usedSymbols active p j).Nonempty then usedSymbols active p j
    else {Classical.choice (inferInstance : Nonempty (C j))}

theorem retainedSymbols_nonempty (active : J → W → Prop) (p : W → ∀ j, C j) (j : J) :
    (retainedSymbols active p j).Nonempty := by
  classical
  unfold retainedSymbols
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty _

theorem mem_retainedSymbols (active : J → W → Prop) (p : W → ∀ j, C j)
    (j : J) (w : W) (hw : active j w) : p w j ∈ retainedSymbols active p j := by
  classical
  have hm : p w j ∈ usedSymbols active p j :=
    Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  unfold retainedSymbols
  rw [ite_eq_left ⟨p w j, hm⟩]
  exact hm

theorem card_retainedSymbols_le (active : J → W → Prop) (p : W → ∀ j, C j) (j : J) :
    (retainedSymbols active p j).card ≤ max 1 (Fintype.card {w : W // active j w}) := by
  classical
  unfold retainedSymbols
  split_ifs with h
  · apply (Finset.card_image_le).trans
    rw [← Fintype.card_subtype]
    exact le_max_right _ _
  · simp only [Finset.card_singleton]
    exact le_max_left _ _

end SingletonTransfer.WitnessAlphabet
