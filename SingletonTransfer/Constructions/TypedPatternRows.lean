module

public import SingletonTransfer.Constructions.TypedPatternSlots
public import SingletonTransfer.Constructions.CSPRowMembership

/-! # Tagged actual row copies of every bounded typed pattern -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

open Finset FiniteCSP LinearBoxHitter

universe u v

variable {Q : Type u} {P : Type v} [Fintype Q] [Fintype P] {H q : ℕ}

def baseOrder (Q : Type u) (P : Type v) [Fintype Q] [Fintype P] (H q : ℕ) : ℕ :=
  Fintype.card (Base Q P H q)

def baseEquiv : Base Q P H q ≃ Fin (baseOrder Q P H q) := Fintype.equivFin _

def rowOrder (Q : Type u) (P : Type v) [Fintype Q] [Fintype P] (H q : ℕ) : ℕ :=
  liftOrder (H + 1) (baseOrder Q P H q) q

abbrev Row (Q : Type u) (P : Type v) [Fintype Q] [Fintype P] (H q : ℕ) :=
  Fin (baseOrder Q P H q + 1) → Fin (rowOrder Q P H q)

abbrev Vertex (Q : Type u) (P : Type v) [Fintype Q] [Fintype P] (H q : ℕ) :=
  Q × (Fin (q * H) × Fin (rowOrder Q P H q))

def encodedTuple (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q) :
    Fin (H + 1) → Fin (baseOrder Q P H q) :=
  fun i => baseEquiv (paddedTuple b type hb p s i)

def code (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q) :
    PotentialClause (H + 1) (baseOrder Q P H q) q :=
  (fun _ => ⟨0, hq⟩, encodedTuple b type hb p s)

theorem code_injective (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) :
    Function.Injective (fun z : Σ p, SlotAssignment (type p) H q => code hq b type hb z.1 z.2) := by
  intro z w h
  apply paddedTuple_code_injective b type hb
  funext i
  apply baseEquiv.injective
  exact congrFun (congrArg Prod.snd h) i

def rows (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q) : Finset (Row Q P H q) :=
  rowsForClause (code hq b type hb p s)

abbrev Occurrence (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) :=
  Σ p : P, Σ s : SlotAssignment (type p) H q, {r : Row Q P H q // r ∈ rows hq b type hb p s}

def occurrenceVertex (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q) (i : Fin (b p)) :
    Vertex Q P H q :=
  (type p i, (s.val i, r (baseEquiv (Sum.inl (type p i, s.val i))).castSucc))

theorem occurrenceVertex_injective (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (p : P) (s : SlotAssignment (type p) H q) (r : Row Q P H q) :
    Function.Injective (occurrenceVertex b type p s r) := by
  intro i j hij
  apply s.property
  exact Prod.ext (congrArg (fun v : Vertex Q P H q => v.1) hij)
    (congrArg (fun v : Vertex Q P H q => v.2.1) hij)

def vertexEmbedding : Vertex Q P H q ↪
    Fin (baseOrder Q P H q) × Fin (rowOrder Q P H q) where
  toFun v := (baseEquiv (Sum.inl (v.1, v.2.1)), v.2.2)
  inj' := by
    rintro ⟨a, s, r⟩ ⟨a', s', r'⟩ h
    have hbase : (a, s) = (a', s') :=
      Sum.inl.inj (baseEquiv.injective (congrArg Prod.fst h))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbase
    exact congrArg (fun z => (a, s, z)) (congrArg Prod.snd h)

theorem vertexEmbedding_occurrence (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (p : P) (s : SlotAssignment (type p) H q)
    (r : Row Q P H q) (i : Fin (b p)) :
    vertexEmbedding (occurrenceVertex b type p s r i) =
      rowClause (encodedTuple b type hb p s) r (Fin.castLE ((hb p).trans (Nat.le_succ H)) i) := by
  simp only [vertexEmbedding, occurrenceVertex, rowClause, encodedTuple,
    paddedTuple_castLE]
  rfl

theorem occurrence_row_injective (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) :
    Function.Injective (fun e : Occurrence hq b type hb => e.2.2.val) := by
  classical
  intro e f h
  obtain ⟨p, s, r, hr⟩ := e
  obtain ⟨p', s', r', hr'⟩ := f
  change r = r' at h
  subst r'
  have hrp : r ∈ liftRows (H + 1) (baseOrder Q P H q) q ∧
      r (Fin.last (baseOrder Q P H q)) ∈ tagBlock (code hq b type hb p s) := by
    exact (mem_rowsForClause (code hq b type hb p s) r).mp hr
  have hrp' : r ∈ liftRows (H + 1) (baseOrder Q P H q) q ∧
      r (Fin.last (baseOrder Q P H q)) ∈ tagBlock (code hq b type hb p' s') := by
    exact (mem_rowsForClause (code hq b type hb p' s') r).mp hr'
  have hc := clause_eq_of_common_tag hrp.2 hrp'.2
  have he : (⟨p, s⟩ : Σ p, SlotAssignment (type p) H q) = ⟨p', s'⟩ :=
    code_injective hq b type hb hc
  cases he
  rfl

end SingletonTransfer.TypedPattern
