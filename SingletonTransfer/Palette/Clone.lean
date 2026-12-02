module

public import SingletonTransfer.Palette.Lagrangian
public import Mathlib.Logic.Function.Basic

/-!
# Cloning colors

A cloning is the full inverse image of a relation under a map of colors. If the
map is onto, every old color has at least one copy and the Lagrangian is unchanged.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {V : Type u} {W : Type v}

section Definition
variable [Fintype W]

/-- Replace each old color by its fiber under `f`, retaining every lift of every
allowed tuple. -/
noncomputable def clone (P : Palette k V) (f : W → V) : Palette k W := by
  classical
  exact ⟨Finset.univ.filter (fun t => f ∘ t ∈ P.tuples)⟩

@[simp] theorem mem_clone {P : Palette k V} {f : W → V} {t : Fin k → W} :
    t ∈ (P.clone f).tuples ↔ f ∘ t ∈ P.tuples := by
  classical
  simp [clone]

/-- Collapsing copies to their original colors preserves allowed tuples. -/
noncomputable def cloneProjection (P : Palette k V) (f : W → V) : Hom (P.clone f) P where
  toFun := f
  map_tuple := fun _ ht => mem_clone.mp ht

/-- Choosing one copy of each color embeds the original relation into its clone. -/
noncomputable def cloneSection (P : Palette k V) {f : W → V} (hf : Function.Surjective f) :
    Hom P (P.clone f) where
  toFun := Function.surjInv hf
  map_tuple := by
    intro t ht
    apply mem_clone.mpr
    simpa [Function.comp_def, Function.surjInv_eq] using ht

theorem Rainbow.clone {P : Palette k V} (hP : P.Rainbow) (f : W → V) :
    (P.clone f).Rainbow := by
  intro t ht i j hij
  apply hP _ (mem_clone.mp ht)
  exact congrArg f hij

theorem Symmetric.clone {P : Palette k V} (hP : P.Symmetric) (f : W → V) :
    (P.clone f).Symmetric := by
  intro σ t ht
  exact mem_clone.mpr (hP σ (f ∘ t) (mem_clone.mp ht))

end Definition

section Weights
variable [Fintype V] [Fintype W]

omit [Fintype V] in
/-- Clone weights aggregate exactly to the weights of the original colors. -/
theorem weightedValue_clone (P : Palette k V) (f : W → V) (w : W → ℝ) :
    weightedValue (P.clone f) w = weightedValue P (pushWeight f w) := by
  classical
  rw [weightedValue_pushWeight]
  simp [weightedValue, clone, Finset.sum_filter]

/-- Cloning with nonempty fibers preserves the Lagrangian. -/
theorem lagrangian_clone (P : Palette k V) {f : W → V} (hf : Function.Surjective f) :
    lagrangian (P.clone f) = lagrangian P :=
  lagrangian_eq_of_homs (cloneProjection P f) (cloneSection P hf)

end Weights
end SingletonTransfer.Palette
