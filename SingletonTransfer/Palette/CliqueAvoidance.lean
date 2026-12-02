module

public import SingletonTransfer.Palette.Cliques
public import SingletonTransfer.Palette.Induced
public import Mathlib.Data.Fintype.EquivFin

/-!
# Complete tuples and a forbidden induced palette

A rainbow palette maps into every complete tuple with enough positions. Thus,
under a homomorphism, fewer than its number of colors can lie in an induced
palette that forbids it.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w

variable {k n : ℕ} {V : Type u} {U : Type v} {W : Type w}
variable [Fintype U] [DecidableEq U] [Fintype W]

/-- A complete tuple has fewer than `card W` positions mapped outside `R` when
the complement of `R` forbids the rainbow palette `J` on `W`. -/
theorem card_positions_outside_lt_of_homFree
    {H : Palette k V} {T : Palette k U} {J : Palette k W}
    (f : Hom H T) {t : Fin n → V} (ht : IsCompleteTuple H t)
    (hJ : J.Rainbow) (R : Finset U) (hfree : (T.induce Rᶜ).HomFree J) :
    (Finset.univ.filter (fun a : Fin n => f (t a) ∉ R)).card < Fintype.card W := by
  classical
  by_contra hlt
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := W) (Nat.le_of_not_gt hlt)
  have hout (w : W) : f (t (e w)) ∉ R := by
    exact (Finset.mem_filter.mp (he ⟨w, rfl⟩)).2
  let g : Hom J (T.induce Rᶜ) :=
    { toFun := fun w => ⟨f (t (e w)), Finset.mem_compl.mpr (hout w)⟩
      map_tuple := by
        intro s hs
        apply mem_induce.mpr
        let a : Fin k ↪ Fin n := ⟨e ∘ s, e.injective.comp (hJ s hs)⟩
        simpa only [a, Function.comp_def, Function.Embedding.coeFn_mk] using
          f.map_tuple (t ∘ a) (ht a) }
  exact hfree ⟨g⟩

end SingletonTransfer.Palette
