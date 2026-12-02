module

public import SingletonTransfer.Ramsey.FiniteSets
public import Mathlib.Data.Finset.Preimage

/-! Finite face Ramsey theory on a specified subset of any ordered ambient type. -/

@[expose] public section

namespace SingletonTransfer.Ramsey

universe u v

theorem exists_mono_subset (d m : ℕ) (κ : Type v) [Fintype κ] [Nonempty κ] :
    ∃ N : ℕ, ∀ (I : Type u) [LinearOrder I] (S : Finset I),
      N ≤ S.card → ∀ C : Face d I → κ,
      ∃ T : Finset I, T ⊆ S ∧ T.card = m ∧
        ∃ c : κ, ∀ e : Face d I, e.val ⊆ T → C e = c := by
  obtain ⟨N, hN⟩ := exists_mono_faces d m κ
  refine ⟨N, ?_⟩
  intro I inst S hS C
  let g : Fin N ↪o I := (Fin.castLEOrderEmb hS).trans (S.orderEmbOfFin rfl)
  obtain ⟨f, c, hc⟩ := hN (fun e => C (Face.map g.toEmbedding e))
  let h : Fin m ↪o I := f.trans g
  let T := Finset.univ.map h.toEmbedding
  refine ⟨T, ?_, ?_, c, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact S.orderEmbOfFin_mem rfl (Fin.castLE hS (f y))
  · simp only [T, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro e he
    obtain ⟨a, _, ha⟩ := Finset.subset_map_iff.mp he
    have hac : a.card = d := by
      have hcard := e.property
      rw [ha, Finset.card_map] at hcard
      exact hcard
    let q : Face d (Fin m) := ⟨a, hac⟩
    have heq : Face.map g.toEmbedding (Face.map f.toEmbedding q) = e := by
      rw [Face.map_comp]
      exact Subtype.ext ha.symm
    exact heq ▸ hc q

end SingletonTransfer.Ramsey
