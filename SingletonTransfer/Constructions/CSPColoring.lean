module

public import SingletonTransfer.Constructions.CSPLinearSatisfiability
public import SingletonTransfer.Constructions.CSPClauseSupports
public import SingletonTransfer.Hypergraph.Uniform
public import Mathlib.Combinatorics.Pigeonhole

/-! Complete coloring constraints and the actual hypergraph of clause supports. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Finset
attribute [local instance] Classical.propDecidable

def coloringBaseOrder (s c : ℕ) : ℕ := (s - 1) * c + 1

def coloringSystem (s c : ℕ) : System s (Fin (coloringBaseOrder s c)) (Fin c) where
  relations ℓ := univ.filter (fun x => Function.Injective x ∧ ∃ a, ∀ i, ℓ i = a)
  injective := by
    intro ℓ x hx
    exact (mem_filter.mp hx).2.1

theorem coloringSystem_not_satisfiable {s c : ℕ} (hs : 0 < s) :
    ¬ (coloringSystem s c).Satisfiable := by
  classical
  rintro ⟨σ,hσ⟩
  have hn : Fintype.card (Fin c) * (s-1) < Fintype.card (Fin (coloringBaseOrder s c)) := by
    simp only [Fintype.card_fin]
    change c * (s-1) < (s-1)*c+1
    rw [Nat.mul_comm c]
    exact Nat.lt_succ_self _
  obtain ⟨a,ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card σ hn
  let A : Finset (Fin (coloringBaseOrder s c)) := univ.filter (fun v => σ v = a)
  have hcard : Fintype.card (Fin s) ≤ Fintype.card A := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    change s ≤ (univ.filter (fun v => σ v = a)).card
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let x : Fin s → Fin (coloringBaseOrder s c) := fun i => (e i).val
  have hx : x ∈ (coloringSystem s c).relations (fun _ => a) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,a,fun _ => rfl⟩
    exact Subtype.val_injective.comp e.injective
  obtain ⟨i,hi⟩ := hσ (fun _ => a) x hx
  exact hi ((mem_filter.mp (e i).property).2)

universe u v
variable {k : ℕ} {J : Type u} {L : Type v} [Fintype J] [Fintype L]

def supportGraph (D : System k J L) : KGraph k J where
  edges := univ.image (clauseSupport D)
  uniform := by
    intro e he
    obtain ⟨c,_,rfl⟩ := mem_image.mp he
    exact (Finset.card_image_of_injective univ (D.injective _ _ c.property)).trans
      (Finset.card_univ.trans (Fintype.card_fin k))

theorem mem_supportGraph (D : System k J L) (e : Finset J) :
    e ∈ (supportGraph D).edges ↔ ∃ c : ActualClause D, clauseSupport D c = e := by
  simp only [supportGraph, mem_image, mem_univ, true_and]

theorem supportGraph_linear [DecidableEq J] (D : System k J L) (hD : D.IsLinear)
    (e f : Finset J) (he : e ∈ (supportGraph D).edges)
    (hf : f ∈ (supportGraph D).edges) (hef : e ≠ f) :
    (e ∩ f).card ≤ 1 := by
  obtain ⟨c,rfl⟩ := (mem_supportGraph D e).mp he
  obtain ⟨d,rfl⟩ := (mem_supportGraph D f).mp hf
  have h := clauseSupport_linear D hD c d (fun h => hef (congrArg (clauseSupport D) h))
  have hinter : @Inter.inter _ (@Finset.instInter _ (Classical.decEq _))
      (clauseSupport D c) (clauseSupport D d) = clauseSupport D c ∩ clauseSupport D d := by
    ext v
    simp
  rw [hinter] at h
  exact h

theorem supportGraph_monochromatic (D : System k J L)
    (hD : ¬ D.Satisfiable)
    (hconstant : ∀ ℓ x, x ∈ D.relations ℓ → ∃ a, ∀ i, ℓ i = a)
    (σ : J → L) :
    ∃ e ∈ (supportGraph D).edges, ∃ a, ∀ v ∈ e, σ v = a := by
  classical
  have hn : ¬ D.Satisfies σ := fun h => hD ⟨σ,h⟩
  simp only [System.Satisfies, not_forall, not_exists, Classical.not_not] at hn
  obtain ⟨ℓ,x,hx,hσ⟩ := hn
  obtain ⟨a,ha⟩ := hconstant ℓ x hx
  refine ⟨System.support x, mem_image.mpr ⟨⟨(ℓ,x),hx⟩,mem_univ _,rfl⟩,a,?_⟩
  intro v hv
  obtain ⟨i,rfl⟩ := (System.mem_support _ _).mp hv
  exact (hσ i).trans (ha i)

end SingletonTransfer.FiniteCSP
