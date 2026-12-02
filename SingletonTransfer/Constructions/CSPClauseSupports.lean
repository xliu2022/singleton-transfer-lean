module

public import SingletonTransfer.Constructions.FiniteCSP
public import SingletonTransfer.Constructions.WeightedLinearConstraints

/-! Actual finite clause indices and their exact ordered support equivalences. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open Finset FiniteConstraints

universe u v w
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {J : Type u} {L : Type v} {V : Type w}
  [Fintype V]

def ActualClause (D : System k J L) :=
  {c : (Fin k → L) × (Fin k → J) // c.2 ∈ D.relations c.1}

instance [Fintype J] [Fintype L] (D : System k J L) : Fintype (ActualClause D) :=
  inferInstanceAs (Fintype {c : (Fin k → L) × (Fin k → J) // c.2 ∈ D.relations c.1})

def clauseSupport (D : System k J L) (c : ActualClause D) : Finset J := System.support c.val.2

theorem clause_position_mem (D : System k J L) (c : ActualClause D) (i : Fin k) :
    c.val.2 i ∈ clauseSupport D c := (System.mem_support _ _).mpr ⟨i,rfl⟩

def clauseEquiv (D : System k J L) (c : ActualClause D) : Fin k ≃ clauseSupport D c :=
  Equiv.ofBijective (fun i => ⟨c.val.2 i,clause_position_mem D c i⟩) (by
    constructor
    · intro i j h
      exact D.injective _ _ c.property (congrArg Subtype.val h)
    · intro j
      obtain ⟨i,hi⟩ := (System.mem_support _ _).mp j.property
      exact ⟨i,Subtype.ext hi⟩)

@[simp] theorem clauseEquiv_val (D : System k J L) (c : ActualClause D) (i : Fin k) :
    (clauseEquiv D c i).val = c.val.2 i := rfl

theorem clauseSupport_nonempty (hk : 0 < k) (D : System k J L) (c : ActualClause D) :
    (clauseSupport D c).Nonempty := ⟨c.val.2 ⟨0,hk⟩,clause_position_mem D c ⟨0,hk⟩⟩

theorem clauseSupport_linear (D : System k J L) (hD : D.IsLinear)
    (c d : ActualClause D) (hcd : c ≠ d) :
    ((clauseSupport D c) ∩ (clauseSupport D d)).card ≤ 1 :=
  hD _ _ c.property _ _ d.property (fun h => hcd (Subtype.ext h))

def clauseRelation (D : System k J L) (H : System k V L) (c : ActualClause D) :
    Finset (clauseSupport D c → V) :=
  univ.filter (fun y => (fun i => y (clauseEquiv D c i)) ∈ H.relations c.val.1)

@[simp] theorem mem_clauseRelation (D : System k J L) (H : System k V L)
    (c : ActualClause D) (y : clauseSupport D c → V) :
    y ∈ clauseRelation D H c ↔
      (fun i => y (clauseEquiv D c i)) ∈ H.relations c.val.1 := by
  simp only [clauseRelation, mem_filter, mem_univ, true_and]

theorem hom_iff_all_clause_relations (D : System k J L) (H : System k V L) (f : J → V) :
    D.Hom H f ↔ ∀ c : ActualClause D,
      (fun j : clauseSupport D c => f j.val) ∈ clauseRelation D H c := by
  constructor
  · intro hf c
    exact (mem_clauseRelation D H c _).mpr (hf _ _ c.property)
  · intro hf ℓ x hx
    exact (mem_clauseRelation D H ⟨(ℓ,x),hx⟩ _).mp (hf ⟨(ℓ,x),hx⟩)

end SingletonTransfer.FiniteCSP
