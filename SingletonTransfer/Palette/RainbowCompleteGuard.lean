module

public import SingletonTransfer.Palette.DirectedGuards
public import SingletonTransfer.Palette.FiniteSearch

/-! The complete rainbow relation supplies an actual member of every sufficiently large guard catalogue. -/

@[expose] public section

namespace SingletonTransfer.Palette

open TestSystem Finset

universe u v
variable {V : Type u} {X : Type v} [Fintype V] [DecidableEq V]
  [Fintype X] [DecidableEq X]

def rainbowComplete (k : ℕ) (V : Type u) [Fintype V] [DecidableEq V] : Palette k V where
  tuples := univ.filter Function.Injective

@[simp] theorem mem_rainbowComplete {k : ℕ} (t : Fin k → V) :
    t ∈ (rainbowComplete k V).tuples ↔ Function.Injective t := by
  simp only [rainbowComplete,mem_filter,mem_univ,true_and]

theorem rainbowComplete_rainbow (k : ℕ) : (rainbowComplete k V).Rainbow :=
  fun t ht => mem_rainbowComplete t |>.mp ht

theorem rainbowComplete_guard (g : X ↪ V) {r : ℝ} (hr : 2 ≤ r*Fintype.card X) :
    (rainbowComplete 3 V).GuardCompletionAtLeast g ((1-r)*Fintype.card X) := by
  classical
  intro f x hx
  let B : Finset X := univ.filter (fun a => g a ∈ univ.image x)
  let D : Finset X := univ.filter (fun a => completeTuple f x (g a) ∈ (rainbowComplete 3 V).tuples)
  have hBc : B.card ≤ 2 := by
    have hB : B.card ≤ (univ.image x).card := card_le_card_of_injOn g
      (fun a ha => (mem_filter.mp ha).2) (fun a _ b _ h => g.injective h)
    have hc : (univ.image x).card ≤ 2 := by
      have hh := card_image_le (f := x) (s := univ)
      simpa only [card_univ,card_otherPositions] using hh
    exact hB.trans hc
  have hsub : Bᶜ ⊆ D := by
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,(mem_rainbowComplete _).mpr (completeTuple_injective f hx ?_)⟩
    intro i hi
    have hB : a ∈ B := mem_filter.mpr ⟨mem_univ _,
      Finset.mem_image.mpr ⟨i,mem_univ _,hi.symm⟩⟩
    exact (mem_compl.mp ha) hB
  have hcount : Fintype.card X ≤ D.card+2 := by
    have hh := card_le_card hsub
    have he := card_add_card_compl B
    omega
  have hcountR : (Fintype.card X : ℝ) ≤ (D.card : ℝ)+2 := by exact_mod_cast hcount
  have hh : (1-r)*Fintype.card X ≤ (D.card : ℝ) := by nlinarith only [hr,hcountR]
  convert hh using 1
  congr 2
  ext a
  simp only [D,mem_filter,mem_univ,true_and]

end SingletonTransfer.Palette
