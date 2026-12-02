module

public import SingletonTransfer.Constructions.LinearChromaticWitness
public import SingletonTransfer.Hypergraph.Faces

/-! # A high-chromatic linear constraint selects a clone with at most one label -/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open Finset

universe u v

attribute [local instance] Classical.propDecidable

variable {R : Type u} [Fintype R] [DecidableEq R]
  {V : Type v} [Fintype V] [DecidableEq V] {s : ℕ}

def commonLabels (L : V → Finset R) (E : Finset V) : Finset R :=
  univ.filter fun a => ∀ v ∈ E, a ∈ L v

theorem exists_one_label_of_monochromatic_constraints
    (G : KGraph s V)
    (hmono : ∀ σ : V → Face 2 R, ∃ E ∈ G.edges, ∃ p, ∀ v ∈ E, σ v = p)
    (L : V → Finset R) (hcommon : ∀ E ∈ G.edges, (commonLabels L E).card ≤ 1) :
    ∃ v, (L v).card ≤ 1 := by
  classical
  by_contra! hn
  have hsub (v : V) : ∃ p ⊆ L v, p.card = 2 := exists_subset_card_eq (by have h := hn v; omega)
  choose p hp hc using hsub
  let σ (v : V) : Face 2 R := ⟨p v, hc v⟩
  obtain ⟨E, hE, a, ha⟩ := hmono σ
  have hpa : a.val ⊆ commonLabels L E := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ x, ?_⟩
    intro v hv
    have he : p v = a.val := congrArg Subtype.val (ha v hv)
    exact hp v (he.symm ▸ hx)
  have hcard := card_le_card hpa
  rw [a.property] at hcard
  have hle := hcommon E hE
  omega

omit [Fintype V] [DecidableEq V] in
theorem exists_one_label_linearChromatic (s : ℕ) (hs : 2 ≤ s)
    (hc : 1 ≤ (Fintype.card R).choose 2)
    (L : Fin (LinearChromatic.witnessOrder s ((Fintype.card R).choose 2)) → Finset R)
    (hcommon : ∀ E ∈ (LinearChromatic.effectiveGraph s ((Fintype.card R).choose 2) hs hc).edges,
      (commonLabels L E).card ≤ 1) : ∃ v, (L v).card ≤ 1 := by
  let e : Face 2 R ≃ Fin ((Fintype.card R).choose 2) :=
    (Fintype.equivFin (Face 2 R)).trans (finCongr Face.card)
  apply exists_one_label_of_monochromatic_constraints
    (LinearChromatic.effectiveGraph s ((Fintype.card R).choose 2) hs hc) ?_ L hcommon
  intro σ
  obtain ⟨E, hE, a, ha⟩ := LinearChromatic.effectiveGraph_monochromatic s
    ((Fintype.card R).choose 2) hs hc (e ∘ σ)
  refine ⟨E, hE, e.symm a, ?_⟩
  intro v hv
  apply e.injective
  rw [e.apply_symm_apply]
  exact ha v hv

end SingletonTransfer
