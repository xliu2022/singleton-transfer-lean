module

public import SingletonTransfer.Structure.EditRelabel

/-! Transporting the normalized edit metric between different finite vertex types. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

@[simp] theorem uniformValue_relabel_equiv (G : KGraph k V) (e : V ≃ W) :
    (G.relabel e).uniformValue = G.uniformValue := by
  rw [uniformValue_eq, uniformValue_eq]
  simp only [relabel, Finset.card_image_of_injective _ (Finset.image_injective e.injective),
    Fintype.card_congr e]

omit [Fintype V] [Fintype W] in
theorem editCount_relabel_equiv_le (G H : KGraph k V) (e : V ≃ W) :
    editCount (G.relabel e) (H.relabel e) ≤ editCount G H := by
  obtain ⟨f, hf⟩ := exists_optimal_editCount G H
  let g : Equiv.Perm W := e.symm.trans (f.trans e)
  have he : (H.relabel e).relabel g = (H.relabel f).relabel e := by
    rw [relabel_comp_equiv, relabel_comp_equiv]
    congr 1
    ext x
    simp [g]
  calc
    _ ≤ edgeDisagreement (G.relabel e) ((H.relabel e).relabel g) := editCount_le _ _ g
    _ = edgeDisagreement G (H.relabel f) := by rw [he, edgeDisagreement_relabel]
    _ = _ := hf

omit [Fintype V] [Fintype W] in
theorem editCount_relabel_equiv (G H : KGraph k V) (e : V ≃ W) :
    editCount (G.relabel e) (H.relabel e) = editCount G H := by
  apply le_antisymm (editCount_relabel_equiv_le G H e)
  have h := editCount_relabel_equiv_le (G.relabel e) (H.relabel e) e.symm
  simpa only [relabel_inverse_equiv] using h

theorem editDistance_relabel_equiv (G H : KGraph k V) (e : V ≃ W) :
    editDistance (G.relabel e) (H.relabel e) = editDistance G H := by
  simp only [editDistance, editScale, editCount_relabel_equiv, Fintype.card_congr e]

end SingletonTransfer.KGraph
