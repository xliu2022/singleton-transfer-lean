module

public import SingletonTransfer.Constructions.TypedRuleCompiler

/-!
# The complete finite catalogue used by the face-rule compiler

It includes every decorated single edge and every decorated input graph,
with all vertex types and all higher-face labels explicit. The catalogue
therefore expresses the actual root and data admissibility conditions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedFaceRule

open Finset

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q]
  {ι : Type v} [Fintype ι] {n : ι → ℕ}
  (D : Finset Q → Type w) [∀ J, Fintype (D J)]

abbrev Decoration (b : ℕ) := Σ type : Fin b → Q, Labels D type

abbrev Accepted (R : Rule k D) {b : ℕ} (G : KGraph k (Fin b)) :=
  {p : Decoration D b // ∀ E, E ∈ G.edges → Admits D R p.1 p.2 E}

def singleEdge (k : ℕ) : KGraph k (Fin k) where
  edges := {univ}
  uniform := by intro E hE; simp only [mem_singleton] at hE; subst E; simp

abbrev Catalogue (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i))) :=
  Accepted D R (singleEdge k) ⊕ Σ i, Accepted D R (F i)

instance (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i))) :
    Fintype (Catalogue D R F) := inferInstanceAs (Fintype (Accepted D R (singleEdge k) ⊕
      Σ i, Accepted D R (F i)))

def catalogueOrder (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i))) : Catalogue D R F → ℕ
  | Sum.inl _ => k
  | Sum.inr p => n p.1

def catalogueType (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i))) :
    ∀ p : Catalogue D R F, Fin (catalogueOrder D R F p) → Q
  | Sum.inl p => p.val.1
  | Sum.inr p => p.2.val.1

def catalogueGraph (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i))) :
    ∀ p : Catalogue D R F, KGraph k (Fin (catalogueOrder D R F p))
  | Sum.inl _ => singleEdge k
  | Sum.inr p => F p.1

def catalogueLabels (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i))) :
    ∀ p : Catalogue D R F, Labels D (catalogueType D R F p)
  | Sum.inl p => p.val.2
  | Sum.inr p => p.2.val.2

omit [Fintype Q] [Fintype ι] [∀ J, Fintype (D J)] in
theorem catalogue_admits (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i)))
    (p : Catalogue D R F) (E : Finset (Fin (catalogueOrder D R F p)))
    (hE : E ∈ (catalogueGraph D R F p).edges) :
    Admits D R (catalogueType D R F p) (catalogueLabels D R F p) E := by
  cases p with
  | inl p => exact p.property E hE
  | inr p => exact p.2.property E hE

def TypeAdmissible {L : Type*} (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i)))
    (τ : Q → Option L) : Prop :=
  (∀ (t : Fin k → Q) (labels : Labels D t), Admits D R t labels univ →
    ∀ a, ¬ ∀ j, τ (t j) = some a) ∧
  (∀ i (t : Fin (n i) → Q) (labels : Labels D t),
    (∀ E, E ∈ (F i).edges → Admits D R t labels E) → ∃ j, τ (t j) ≠ none)

omit [Fintype Q] [Fintype ι] [∀ J, Fintype (D J)] in
theorem typeAdmissible_of_catalogue {L : Type*}
    (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i))) (τ : Q → Option L)
    (h : TypedPattern.Admissible F (catalogueOrder D R F) (catalogueType D R F)
      (catalogueGraph D R F) τ) : TypeAdmissible D R F τ := by
  constructor
  · intro t labels hallowed a hcolor
    let p : Accepted D R (singleEdge k) := ⟨⟨t, labels⟩, by
      intro E hE
      have he : E = univ := mem_singleton.mp hE
      subst E
      exact hallowed⟩
    obtain ⟨J, hJ⟩ := h (Sum.inl p)
    apply J.independent a univ (mem_singleton_self _)
    intro j _
    rw [hJ]
    exact hcolor j
  · intro i t labels hallowed
    let p : Accepted D R (F i) := ⟨⟨t, labels⟩, hallowed⟩
    obtain ⟨J, hJ⟩ := h (Sum.inr ⟨i, p⟩)
    obtain ⟨j, hj⟩ := J.data_free i (KGraph.Embedding.refl (F i))
    refine ⟨j, ?_⟩
    have hc : J.color j = τ (t j) := congrFun hJ j
    intro heq
    exact hj (hc.trans heq)

omit [Fintype Q] [Fintype ι] [∀ J, Fintype (D J)] in
theorem catalogueOrder_le (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i)))
    {H : ℕ} (hk : k ≤ H) (hn : ∀ i, n i ≤ H) (p : Catalogue D R F) :
    catalogueOrder D R F p ≤ H := by
  cases p with
  | inl _ => exact hk
  | inr p => exact hn p.1

/-- A genuine finite graph, with one common assignment of every actual
higher-face index, forces exactly the required type admissibility. -/
theorem exists_type_admissible_compiler [∀ J, Nonempty (D J)]
    {L : Type*} [Fintype L] (R : Rule k D) (F : ∀ i, KGraph k (Fin (n i)))
    {H : ℕ} (hk : k ≤ H) (hn : ∀ i, n i ≤ H) :
    ∃ labels : Labels D
        (Prod.fst : TypedPattern.Vertex Q (Catalogue D R F) H (Fintype.card (Option L)) → Q),
      ∀ _J : KGraph.JoinPartition F (graph D R Prod.fst labels) L,
        ∃ τ : Q → Option L, TypeAdmissible D R F τ := by
  obtain ⟨labels, hlabels⟩ := TypedPattern.exists_admissible_rule_compiler (L := L) F
    (catalogueOrder D R F) (catalogueType D R F) (catalogueOrder_le D R F hk hn)
    (catalogueGraph D R F) D R (catalogueLabels D R F) (catalogue_admits D R F)
  refine ⟨labels, ?_⟩
  intro J
  obtain ⟨τ, hτ⟩ := hlabels J
  exact ⟨τ, typeAdmissible_of_catalogue D R F τ hτ⟩

end SingletonTransfer.TypedFaceRule
