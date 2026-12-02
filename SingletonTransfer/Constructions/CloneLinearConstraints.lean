module

public import SingletonTransfer.Constructions.LinearChromaticWitness
public import SingletonTransfer.Hypergraph.Blowup

/-! # Actual linear constraint copies inside the clone classes of a core -/

@[expose] public section

namespace SingletonTransfer.KGraph

open Finset

universe u v

variable {s k M : ℕ} {V : Type u} {W : Type v}
  [Fintype V] [DecidableEq V] [DecidableEq W]

def cloneClass (v : V) : W ↪ V × W where
  toFun w := (v, w)
  inj' := fun _ _ h => congrArg Prod.snd h

def cloneConstraints (R : KGraph s W) : KGraph s (V × W) where
  edges := univ.biUnion (fun v : V => R.edges.image (fun E => E.image (cloneClass v)))
  uniform := by
    intro E hE
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hE
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hv
    rw [card_image_of_injective _ (cloneClass v).injective]
    exact R.uniform S hS

@[simp] theorem mem_cloneConstraints (R : KGraph s W) (E : Finset (V × W)) :
    E ∈ (cloneConstraints (V := V) R).edges ↔ ∃ v : V, ∃ S ∈ R.edges, S.image (cloneClass v) = E := by
  simp only [cloneConstraints, mem_biUnion, mem_univ, true_and, mem_image]

theorem cloneConstraints_linear (R : KGraph s W)
    (hR : ∀ E ∈ R.edges, ∀ S ∈ R.edges, E ≠ S → (E ∩ S).card ≤ 1)
    (E S : Finset (V × W)) (hE : E ∈ (cloneConstraints (V := V) R).edges)
    (hS : S ∈ (cloneConstraints (V := V) R).edges) (hne : E ≠ S) : (E ∩ S).card ≤ 1 := by
  obtain ⟨v, E₀, hE₀, rfl⟩ := (mem_cloneConstraints R E).mp hE
  obtain ⟨w, S₀, hS₀, rfl⟩ := (mem_cloneConstraints R S).mp hS
  by_cases hvw : v = w
  · subst w
    rw [← image_inter E₀ S₀ (cloneClass v).injective,
      card_image_of_injective _ (cloneClass v).injective]
    exact hR E₀ hE₀ S₀ hS₀ (fun h => hne (congrArg (fun E => E.image (cloneClass v)) h))
  · have hd : Disjoint (E₀.image (cloneClass v)) (S₀.image (cloneClass w)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨a, _, ha⟩ := mem_image.mp hx
      obtain ⟨b, _, hb⟩ := mem_image.mp hy
      exact hvw (congrArg Prod.fst (ha.trans hb.symm))
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty]
    omega

theorem blowup_edge_meets_clone_constraint (G : KGraph k V) (R : KGraph s (Fin M))
    (E S : Finset (V × Fin M)) (hE : E ∈ (G.blowup M).edges)
    (hS : S ∈ (cloneConstraints (V := V) R).edges) : (E ∩ S).card ≤ 1 := by
  obtain ⟨v, S₀, _, rfl⟩ := (mem_cloneConstraints R S).mp hS
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨x₀, _, hx₀⟩ := mem_image.mp (mem_inter.mp hx).2
  obtain ⟨y₀, _, hy₀⟩ := mem_image.mp (mem_inter.mp hy).2
  apply (blowupProjection G M).injective_on_edge hE (mem_inter.mp hx).1 (mem_inter.mp hy).1
  rw [← hx₀, ← hy₀]
  rfl

end SingletonTransfer.KGraph
