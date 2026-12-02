module

public import SingletonTransfer.Constructions.CodegreeJoin
public import SingletonTransfer.Constructions.Direct

/-! The concrete codegree join avoids the direct obstruction. -/

@[expose] public section

namespace SingletonTransfer.CodegreeJoin

universe u v
variable {V : Type u} {W : Type v}
  [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

def color {q t : ℕ} : JoinVertex V q t → Option (Fin q)
  | .inl _ => none
  | .inr (i,_) => some i

def partition (F : ThreeGraph W) (G : ThreeGraph V) (q t : ℕ)
    (hfree : G.Free F) : Direct.JoinPartition F (graph G q t) (Fin q) where
  color := color
  independent := by
    intro i x y z hx hy hz he
    cases x <;> cases y <;> cases z <;>
      simp_all [color,edge_roots]
  data_free := by
    intro f
    by_contra h
    push Not at h
    have hl : ∀ x : W, ∃ a : V, f x = Sum.inl a := by
      intro x
      cases hx : f x with
      | inl a => exact ⟨a,rfl⟩
      | inr p => have hh := h x; simp [hx,color] at hh
    choose g hg using hl
    apply hfree
    refine ⟨{ toFun := g, injective := ?_, map_edge := ?_ }⟩
    · intro x y he
      apply f.injective
      rw [hg x,hg y,he]
    · intro x y z he
      have hh := f.map_edge he
      rw [hg x,hg y,hg z,edge_data] at hh
      exact hh

/-- The lower-bound host is free of the exact recursively defined obstruction. -/
theorem free_direct (F : ThreeGraph W) (G : ThreeGraph V) (q t : ℕ)
    (hfree : G.Free F) : (graph G q t).Free (Direct.graph F q) :=
  Direct.free_of_joinPartition F (graph G q t) q (Fin q) (Fintype.card_fin q)
    (partition F G q t hfree)

end SingletonTransfer.CodegreeJoin
