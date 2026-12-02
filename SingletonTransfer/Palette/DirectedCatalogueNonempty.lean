module

public import SingletonTransfer.Palette.DirectedGuardCatalogue
public import SingletonTransfer.Palette.RainbowCompleteGuard

/-! A computable complete entry makes the directed catalogue nonempty. -/

@[expose] public section

namespace SingletonTransfer.Palette.DirectedGuardCatalogue

open Finset

def completeEntry (F : FiniteDirectedFamily) (q n : ℕ) (hn : 2*q+1 ≤ n) : Index F q n := by
  let b : Fin F.size := ⟨0,F.size_pos⟩
  refine ⟨b,⟨rainbowComplete 3 (Color F q n),rainbowComplete_rainbow 3,?_,?_⟩⟩
  · intro t ht
    apply (mem_rainbowComplete _).mpr
    apply Sum.inl_injective.comp
    intro i j hij
    exact F.rainbow b _ ht (congrArg Prod.fst hij)
  · apply (guardTest_iff _).mpr
    have hden : (0 : ℝ) < 2*(q : ℝ)+1 := by positivity
    have hnr : 2*(q : ℝ)+1 ≤ n := by exact_mod_cast hn
    have hrn : 2 ≤ directedGuardDeficit q*(n : ℝ) := by
      unfold directedGuardDeficit
      rw [show 2/(2*(q : ℝ)+1)*(n : ℝ) = 2*n/(2*(q : ℝ)+1) by ring]
      exact (le_div_iff₀ hden).mpr (by linarith only [hnr])
    intro f x hx
    have hgood := rainbowComplete_guard (r := directedGuardDeficit q)
      (⟨Sum.inr,Sum.inr_injective⟩ : Fin n ↪ Color F q n)
      (by simpa only [Fintype.card_fin] using hrn) f x hx
    simp only [Fintype.card_fin] at hgood
    convert hgood using 1

theorem index_nonempty (F : FiniteDirectedFamily) (q n : ℕ) (hn : 2*q+1 ≤ n) :
    Nonempty (Index F q n) := ⟨completeEntry F q n hn⟩

end SingletonTransfer.Palette.DirectedGuardCatalogue
