module

public import SingletonTransfer.Constructions.EffectiveMixedTree
public import SingletonTransfer.Hypergraph.Padding

/-! # Finite family input normalization by actual isolated-vertex padding -/

@[expose] public section

namespace SingletonTransfer.FiniteEdgeFamily

open scoped BigOperators

universe u v

variable {k m f : ℕ} {ι : Type u} {C : ι → Type v}

def pack (F : ∀ i, KGraph k (C i)) (ei : ι ≃ Fin m)
    (ev : ∀ i, C i ↪ Fin f) (hm : 0 < m) (hf : 0 < f)
    (hF : ∀ i, (F i).edges.Nonempty) : FiniteEdgeFamily k where
  size := m
  order := f
  size_pos := hm
  order_pos := hf
  graph j := (F (ei.symm j)).pad (ev (ei.symm j))
  has_edge j := (F (ei.symm j)).pad_has_edge (ev (ei.symm j)) (hF (ei.symm j))

def commonOrder {m : ℕ} (h : Fin m → ℕ) : ℕ := max 1 (∑ i, h i)

theorem commonOrder_pos {m : ℕ} (h : Fin m → ℕ) : 0 < commonOrder h :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem le_commonOrder {m : ℕ} (h : Fin m → ℕ) (i : Fin m) : h i ≤ commonOrder h :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (le_max_right _ _)

/-- On ordinary finite input encodings the normalization itself is computable. -/
def ofOrdinalFamily {m : ℕ} (h : Fin m → ℕ) (F : ∀ i, KGraph k (Fin (h i)))
    (hm : 0 < m) (hF : ∀ i, (F i).edges.Nonempty) : FiniteEdgeFamily k :=
  pack F (Equiv.refl (Fin m)) (fun i => Fin.castLEEmb (le_commonOrder h i))
    hm (commonOrder_pos h) hF

end SingletonTransfer.FiniteEdgeFamily
