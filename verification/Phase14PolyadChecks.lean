module

public import SingletonTransfer.Regularity.PolyadRegularity
public import Mathlib.Tactic.FinCases

/-!
Boundary checks for actual labelled polyads. Each cluster has two vertices.
Each pair cell is labelled by AND: label one exactly when both vertices are
one. Both labels occur on every pair, but the eight triple-label profiles have
unequal fiber sizes and three profiles are empty.
-/

@[expose] public section

namespace SingletonTransfer.Regularity.Phase14PolyadChecks

open scoped BigOperators

def pairAnd (X : Face 2 (Fin 3)) (a : LocalVertices (fun _ : Fin 3 => Fin 2) X.val) :
    Fin 2 := if ∀ i, a i = 1 then 1 else 0

abbrev andPartition : FacePartition 3 (Fin 3) (fun _ => Fin 2) where
  size := fun _ => 2
  size_pos := fun _ => by decide
  label := pairAnd
  label_surjective := by
    intro X c
    fin_cases c
    · refine ⟨fun _ => 0, ?_⟩
      have hnon : ¬ ∀ i : X.val, (0 : Fin 2) = 1 := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < X.val.card by rw [X.property]; decide)
        intro h
        exact (by decide : (0 : Fin 2) ≠ 1) (h ⟨i, hi⟩)
      simp only [pairAnd, hnon, ite_false]
      rfl
    · exact ⟨fun _ => 1, by simp [pairAnd]⟩

abbrev edge : Face 3 (Fin 3) := ⟨Finset.univ, by decide⟩

def assignment (a : Fin 3 → Fin 2) : LocalVertices (fun _ : Fin 3 => Fin 2) edge.val :=
  fun i => a i.val

theorem assignment_injective : Function.Injective assignment := by
  intro a b h
  funext i
  exact congrFun h ⟨i, Finset.mem_univ i⟩

theorem assignment_surjective : Function.Surjective assignment := by
  intro a
  exact ⟨fun i => a ⟨i, Finset.mem_univ i⟩, rfl⟩

theorem edge_order (i : Fin 3) : edge.val.orderEmbOfFin edge.property i = i := by
  have h : edge.val.orderEmbOfFin edge.property = (OrderIso.refl (Fin 3)).toOrderEmbedding := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact Finset.mem_univ j
  exact congrArg (fun f : Fin 3 ↪o Fin 3 => f i) h

theorem profile_assignment (a : Fin 3 → Fin 2) (i : Fin 3) :
    andPartition.profile edge (assignment a) i =
      if ∀ j : Fin 3, j ≠ i → a j = 1 then (1 : Fin 2) else 0 := by
  change (if ∀ j : (KGraph.faceTuple edge.val edge.property i).val,
      a j.val = 1 then (1 : Fin 2) else 0) = _
  congr 1
  change (∀ j : (edge.val.erase (edge.val.orderEmbOfFin edge.property i)),
    a j.val = 1) = _
  rw [edge_order]
  apply propext
  constructor
  · intro h j hji
    exact h ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
  · intro h j
    exact h j.val (Finset.mem_erase.mp j.property).1

theorem cell_card_eq_filter (p : andPartition.Profile edge) :
    (andPartition.cell edge p).card =
      (Finset.univ.filter fun a : Fin 3 → Fin 2 =>
        (fun i : Fin 3 => if ∀ j : Fin 3, j ≠ i → a j = 1 then (1 : Fin 2) else 0) = p).card := by
  classical
  have hset : andPartition.cell edge p =
      (Finset.univ.filter fun a : Fin 3 → Fin 2 =>
        (fun i : Fin 3 => if ∀ j : Fin 3, j ≠ i → a j = 1 then (1 : Fin 2) else 0) = p).image
          assignment := by
    ext a
    obtain ⟨b, rfl⟩ := assignment_surjective a
    simp only [FacePartition.cell, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hp : andPartition.profile edge (assignment b) =
        fun i : Fin 3 => if ∀ j : Fin 3, j ≠ i → b j = 1 then (1 : Fin 2) else 0 := by
      funext i
      exact profile_assignment b i
    constructor
    · intro h
      exact ⟨b, hp.symm.trans h, rfl⟩
    · rintro ⟨c, hc, hcb⟩
      have hbc := assignment_injective hcb
      subst c
      exact hp.trans hc
  rw [hset, Finset.card_image_of_injective _ assignment_injective]

example : (andPartition.cell edge (![0, 0, 0] : Fin 3 → Fin 2)).card = 4 := by
  rw [cell_card_eq_filter]
  decide

example : (andPartition.cell edge (![1, 0, 0] : Fin 3 → Fin 2)).card = 1 := by
  rw [cell_card_eq_filter]
  decide

example : (andPartition.cell edge (![0, 1, 0] : Fin 3 → Fin 2)).card = 1 := by
  rw [cell_card_eq_filter]
  decide

example : (andPartition.cell edge (![0, 0, 1] : Fin 3 → Fin 2)).card = 1 := by
  rw [cell_card_eq_filter]
  decide

example : (andPartition.cell edge (![1, 1, 1] : Fin 3 → Fin 2)).card = 1 := by
  rw [cell_card_eq_filter]
  decide

example : (andPartition.cell edge (![1, 1, 0] : Fin 3 → Fin 2)).card = 0 := by
  rw [cell_card_eq_filter]
  decide

example : (andPartition.cell edge (![1, 0, 1] : Fin 3 → Fin 2)).card = 0 := by
  rw [cell_card_eq_filter]
  decide

example : (andPartition.cell edge (![0, 1, 1] : Fin 3 → Fin 2)).card = 0 := by
  rw [cell_card_eq_filter]
  decide

example : (∑ p : andPartition.Profile edge, (andPartition.cell edge p).card) = 8 := by
  rw [andPartition.sum_card_cell]
  have hcard := Fintype.card_congr (Equiv.ofBijective assignment
    ⟨assignment_injective, assignment_surjective⟩)
  calc
    _ = Fintype.card (Fin 3 → Fin 2) := hcard.symm
    _ = 8 := by decide

end SingletonTransfer.Regularity.Phase14PolyadChecks
