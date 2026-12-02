module

public import SingletonTransfer.Hypergraph.CliqueFive
public import SingletonTransfer.Hypergraph.FaceIncidenceSums
public import Mathlib.Data.ZMod.Basic

/-! The explicit three-colour seed: the sum of the face colours is one
in F₃. In K₅³ every pair occurs exactly three times, whereas there are
ten triples. Summing the edge equations proves the obstruction. -/

@[expose] public section

namespace SingletonTransfer.CherrySeed

open scoped BigOperators

def ternaryPalette : Palette 3 (ZMod 3) where
  tuples := Finset.univ.filter fun t => ∑ i, t i = 1

@[simp] theorem mem_ternaryPalette (t : Fin 3 → ZMod 3) :
    t ∈ ternaryPalette.tuples ↔ ∑ i, t i = 1 := by
  simp only [ternaryPalette,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cliqueFive_pair_multiplicity (s : Face 2 (Fin 5)) :
    (Finset.univ.filter fun e : Face 3 (Fin 5) => s.val ⊆ e.val).card = 3 := by
  have h : ∀ s : Face 2 (Fin 5),
      (Finset.univ.filter fun e : Face 3 (Fin 5) => s.val ⊆ e.val).card = 3 := by decide
  exact h s

theorem cliqueFive_faceSum_zero (χ : Face 2 (Fin 5) → ZMod 3) :
    (∑ e : Face 3 (Fin 5), ∑ i : Fin 3, χ (KGraph.faceTuple e.val e.property i)) = 0 := by
  classical
  simp_rw [KGraph.sum_faceTuple χ _ _ (by decide : 0 < 3)]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [← Finset.sum_filter, Finset.sum_const, cliqueFive_pair_multiplicity]
  rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]

theorem no_cliqueFive_colouring :
    ¬ Nonempty (KGraph.FaceColouring KGraph.cliqueFive ternaryPalette) := by
  rintro ⟨χ⟩
  have hχ (e : Face 3 (Fin 5)) :
      (∑ i : Fin 3, χ (KGraph.faceTuple e.val e.property i)) = 1 := by
    have h := (mem_ternaryPalette _).mp
      (χ.map_edge e.val ((KGraph.mem_cliqueFive _).mpr e.property))
    exact h
  have hs : (0 : ZMod 3) = ∑ _e : Face 3 (Fin 5), (1 : ZMod 3) := by
    rw [← cliqueFive_faceSum_zero χ]
    exact Finset.sum_congr rfl (fun e _ => hχ e)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Face.card,Fintype.card_fin] at hs
  change (0 : ZMod 3) = 1 at hs
  exact zero_ne_one hs

end SingletonTransfer.CherrySeed
