module

public import SingletonTransfer.Weighted.PrescribedConditionalLaw
public import SingletonTransfer.Weighted.UniformRestriction

/-! # Restricting an actual punctured law to a dense allowed neighborhood -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open Finset WeightedKernel Reduced.Sampling

universe u v

variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P}

omit [Fintype P] [DecidableEq P] in
theorem mean_freeVal_le_uniform_subset (a : S ↪ X) (E : Finset X)
    (hE : ∀ x ∈ E, x ∉ Set.range (a : S → X))
    (hn : 0 < Fintype.card X) {r : ℝ} (hr : r < 1)
    (hcard : (1 - r) * Fintype.card X ≤ (E.card : ℝ))
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    mean (uniformWeight (FreeVal a)) (fun x => f x.val) ≤
      mean (uniformWeight E) (fun x => f x.val) + r := by
  have hEpos : 0 < E.card := by
    have hn' : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr hn
    have hpos := mul_pos (sub_pos.mpr hr) hn'
    exact_mod_cast (hpos.trans_le hcard)
  let instE : Nonempty E := (Finset.nonempty_coe_sort).mpr (Finset.card_pos.mp hEpos)
  let emb : E ↪ FreeVal a := ⟨fun x => ⟨x.val, hE x.val x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : FreeVal a => z.val) h)⟩
  let instFree : Nonempty (FreeVal a) := Nonempty.map emb instE
  have hsize : (Fintype.card (FreeVal a) : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Fintype.card_subtype_le (fun x => x ∉ Set.range (a : S → X))
  have hscale := mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr hr.le)
  have hloss : (Fintype.card (FreeVal a) : ℝ) - Fintype.card E ≤
      r * Fintype.card (FreeVal a) := by
    rw [Fintype.card_coe]
    linarith
  exact mean_uniform_le_restriction emb (fun x => f x.val) (fun x => hf x.val) hloss

end SingletonTransfer.PrescribedInjection
