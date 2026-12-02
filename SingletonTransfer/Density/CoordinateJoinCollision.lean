module

public import SingletonTransfer.Density.CoordinateJoinFinite
public import SingletonTransfer.Regularity.TypeMapCollisions

/-! # The actual birthday loss for coordinate joins -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoordinateJoin

attribute [local instance] Classical.propDecidable

universe u v

variable {k : ℕ} {V : Type u} {W : Type v}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem collision_card_equiv (e : V ≃ W) :
    (collisionTuples k V).card = (collisionTuples k W).card := by
  apply Finset.card_bij (fun x _ => e ∘ x)
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hinj
    apply (Finset.mem_filter.mp hx).2
    intro i j hij
    exact hinj (congrArg e hij)
  · intro x _ y _ h
    funext i
    exact e.injective (congrFun h i)
  · intro y hy
    refine ⟨e.symm ∘ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro hinj
      apply (Finset.mem_filter.mp hy).2
      intro i j hij
      exact hinj (congrArg e.symm hij)
    · funext i
      simp

omit [Fintype W] [DecidableEq W] in
theorem collision_card_le (hn : 0 < Fintype.card V) :
    ((collisionTuples k V).card : ℝ) ≤
      ((k.choose 2 : ℝ) / Fintype.card V) * (Fintype.card V : ℝ) ^ k := by
  rw [collision_card_equiv (Fintype.equivFin V)]
  have h := Regularity.PartiteComplex.card_noninjective_uniform_div_le
    (J := Fin k) hn
  simp only [Fintype.card_fin] at h
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) k)).mp h

end SingletonTransfer.CoordinateJoin
