module

public import SingletonTransfer.Hypergraph.GeneralCodegree
public import SingletonTransfer.Hypergraph.Blowup

/-! Codegrees and actual induced samples in arbitrary uniformity. -/

@[expose] public section

namespace SingletonTransfer.KGraph

open TestSystem
open Finset

universe u v
variable {k : ℕ} {V : Type u} {W : Type v}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem completions_clone (G : KGraph k V) (g : W → V) (f : Fin k)
    (x : OtherPositions f → W) :
    (G.clone g).completions f x =
      univ.filter (fun w => g w ∈ G.completions f (g ∘ x)) := by
  ext w
  simp only [completions, mem_filter, mem_univ, true_and, toPalette_clone,
    Palette.mem_clone, completeTuple_comp]

omit [Fintype W] [DecidableEq W] in
theorem hasMinCodegree_iff_completions (G : KGraph k V) (f : Fin k) (d : ℝ) :
    G.HasMinCodegree d ↔ ∀ x : OtherPositions f → V,
      Function.Injective x → d ≤ (G.completions f x).card := by
  constructor
  · intro h x hx
    rw [completions_eq_neighbors]
    apply h
    rw [card_prefixEdge f x hx]
    have := f.isLt
    omega
  · intro h e he
    have hc : Fintype.card (OtherPositions f) = Fintype.card e := by
      rw [card_otherPositions,Fintype.card_coe]
      omega
    let b := Fintype.equivOfCardEq hc
    let x : OtherPositions f → V := fun i => (b i).val
    have hx : Function.Injective x := Subtype.val_injective.comp b.injective
    have heq : prefixEdge f x = e := by
      ext v
      simp only [prefixEdge,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact (b i).property
      · intro hv
        exact ⟨b.symm ⟨v,hv⟩,by simp only [x,Equiv.apply_symm_apply]⟩
    have hd := h x hx
    rw [completions_eq_neighbors,heq] at hd
    exact hd

end SingletonTransfer.KGraph
