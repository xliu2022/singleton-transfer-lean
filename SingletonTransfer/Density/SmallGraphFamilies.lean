module

public import SingletonTransfer.Density.GeneralCodegreeForcing

/-! Finite families with two or three different actual vertex types. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u

def pairVertex (V W : Type u) : Bool → Type u
  | false => V
  | true => W

instance pairVertexFintype (V W : Type u) [Fintype V] [Fintype W] (b : Bool) :
    Fintype (pairVertex V W b) := by cases b <;> dsimp [pairVertex] <;> infer_instance

instance pairVertexDecidableEq (V W : Type u) [DecidableEq V] [DecidableEq W] (b : Bool) :
    DecidableEq (pairVertex V W b) := by cases b <;> dsimp [pairVertex] <;> infer_instance

def pairFamily {k : ℕ} {V W : Type u} (F : KGraph k V) (G : KGraph k W) :
    ∀ b, KGraph k (pairVertex V W b)
  | false => F
  | true => G

def tripleVertex (V W X : Type u) : Option Bool → Type u
  | none => V
  | some false => W
  | some true => X

instance tripleVertexFintype (V W X : Type u) [Fintype V] [Fintype W] [Fintype X]
    (b : Option Bool) : Fintype (tripleVertex V W X b) := by
  cases b with
  | none => exact inferInstanceAs (Fintype V)
  | some b => cases b <;> dsimp [tripleVertex] <;> infer_instance

instance tripleVertexDecidableEq (V W X : Type u)
    [DecidableEq V] [DecidableEq W] [DecidableEq X] (b : Option Bool) :
    DecidableEq (tripleVertex V W X b) := by
  cases b with
  | none => exact inferInstanceAs (DecidableEq V)
  | some b => cases b <;> dsimp [tripleVertex] <;> infer_instance

def tripleFamily {k : ℕ} {V W X : Type u}
    (F : KGraph k V) (G : KGraph k W) (H : KGraph k X) :
    ∀ b, KGraph k (tripleVertex V W X b)
  | none => F
  | some false => G
  | some true => H

theorem pairFamily_has_edge {k : ℕ} {V W : Type u} (F : KGraph k V) (G : KGraph k W)
    (hF : F.edges.Nonempty) (hG : G.edges.Nonempty) :
    ∀ i, (pairFamily F G i).edges.Nonempty := by
  intro i; cases i
  · exact hF
  · exact hG

theorem tripleFamily_has_edge {k : ℕ} {V W X : Type u}
    (F : KGraph k V) (G : KGraph k W) (H : KGraph k X)
    (hF : F.edges.Nonempty) (hG : G.edges.Nonempty) (hH : H.edges.Nonempty) :
    ∀ i, (tripleFamily F G H i).edges.Nonempty := by
  intro i
  cases i with
  | none => exact hF
  | some b => cases b
              · exact hG
              · exact hH

end SingletonTransfer.KGraph
