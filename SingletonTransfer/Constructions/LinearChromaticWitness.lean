module

public import SingletonTransfer.Constructions.CSPColoring
public import SingletonTransfer.Hypergraph.ColoringRelabel

/-! A finite, explicitly bounded search for a linear hypergraph of high weak chromatic number. -/

@[expose] public section

namespace SingletonTransfer.LinearChromatic

open Finset FiniteCSP

def witnessOrder (s c : ℕ) : ℕ :=
  coloringBaseOrder s c * liftOrder s (coloringBaseOrder s c) c

def IsWitness {N : ℕ} (s c : ℕ) (R : Finset (Finset (Fin N))) : Prop :=
  (∀ e ∈ R, e.card = s) ∧
  (∀ e ∈ R, ∀ f ∈ R, e ≠ f → (e ∩ f).card ≤ 1) ∧
  ∀ σ : Fin N → Fin c, ∃ e ∈ R, ∃ a, ∀ v ∈ e, σ v = a

instance {N s c : ℕ} (R : Finset (Finset (Fin N))) : Decidable (IsWitness s c R) := by
  unfold IsWitness
  infer_instance

theorem witnessOrder_pos (s c : ℕ) : 0 < witnessOrder s c :=
  Nat.mul_pos (Nat.succ_pos _) (liftOrder_pos _ _ _)

theorem exists_witness_at_order {s c : ℕ} (hs : 2 ≤ s) (hc : 1 ≤ c) :
    ∃ R : Finset (Finset (Fin (witnessOrder s c))), IsWitness s c R := by
  classical
  let C := coloringSystem s c
  let D := linearLift C
  let G := supportGraph D
  let e : Fin (coloringBaseOrder s c) × Fin (liftOrder s (coloringBaseOrder s c) c) ≃
      Fin (witnessOrder s c) := finProdFinEquiv
  let H := G.relabel e
  have hD : ¬ D.Satisfiable := fun h =>
    coloringSystem_not_satisfiable (by omega) ((linearLift_satisfiable_iff (by omega) C).mp h)
  have hconstant : ∀ ℓ x, x ∈ D.relations ℓ → ∃ a, ∀ i, ℓ i = a := by
    intro ℓ x hx
    have h := linearLift_hom C ℓ x hx
    exact (mem_filter.mp h).2.2
  refine ⟨H.edges,H.uniform,?_,?_⟩
  · exact G.relabel_linear e (fun a ha b hb hab =>
      supportGraph_linear D (linearLift_isLinear C) a b ha hb hab)
  · exact G.relabel_monochromatic e (supportGraph_monochromatic D hD hconstant)

def candidates (s c : ℕ) : Finset (Finset (Finset (Fin (witnessOrder s c)))) :=
  univ.filter (IsWitness s c)

theorem candidates_nonempty {s c : ℕ} (hs : 2 ≤ s) (hc : 1 ≤ c) :
    (candidates s c).Nonempty := by
  obtain ⟨R,hR⟩ := exists_witness_at_order hs hc
  exact ⟨R,mem_filter.mpr ⟨mem_univ _,hR⟩⟩

/-- An executable finite minimum; the proof of existence is erased. -/
def effectiveEdges (s c : ℕ) (hs : 2 ≤ s) (hc : 1 ≤ c) :
    Finset (Finset (Fin (witnessOrder s c))) := by
  let : LinearOrder (Finset (Finset (Fin (witnessOrder s c)))) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (candidates s c).min' (candidates_nonempty hs hc)

theorem effectiveEdges_spec (s c : ℕ) (hs : 2 ≤ s) (hc : 1 ≤ c) :
    IsWitness s c (effectiveEdges s c hs hc) := by
  let : LinearOrder (Finset (Finset (Fin (witnessOrder s c)))) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (mem_filter.mp (min'_mem _ (candidates_nonempty hs hc))).2

def effectiveGraph (s c : ℕ) (hs : 2 ≤ s) (hc : 1 ≤ c) :
    KGraph s (Fin (witnessOrder s c)) where
  edges := effectiveEdges s c hs hc
  uniform := (effectiveEdges_spec s c hs hc).1

theorem effectiveGraph_linear (s c : ℕ) (hs : 2 ≤ s) (hc : 1 ≤ c)
    (e f : Finset (Fin (witnessOrder s c)))
    (he : e ∈ (effectiveGraph s c hs hc).edges) (hf : f ∈ (effectiveGraph s c hs hc).edges)
    (hef : e ≠ f) : (e ∩ f).card ≤ 1 :=
  (effectiveEdges_spec s c hs hc).2.1 e he f hf hef

theorem effectiveGraph_monochromatic (s c : ℕ) (hs : 2 ≤ s) (hc : 1 ≤ c)
    (σ : Fin (witnessOrder s c) → Fin c) :
    ∃ e ∈ (effectiveGraph s c hs hc).edges, ∃ a, ∀ v ∈ e, σ v = a :=
  (effectiveEdges_spec s c hs hc).2.2 σ

end SingletonTransfer.LinearChromatic
