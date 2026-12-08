module

public import SingletonTransfer.Hypergraph.EdgeDensity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # The concrete three-graphs F₅ and K₄ minus one edge -/

@[expose] public section

namespace SingletonTransfer.Constructions

open KGraph

/-- The manuscript's `F₅ = {123,124,345}`, with vertices numbered from zero. -/
def f5 : KGraph 3 (Fin 5) where
  edges := {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide

/-- Three of the four triples on four vertices. -/
def k4Minus : KGraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide

theorem f5_edges_nonempty : f5.edges.Nonempty := by decide
theorem k4Minus_edges_nonempty : k4Minus.edges.Nonempty := by decide

@[simp] theorem f5_edge012 : {0, 1, 2} ∈ f5.edges := by decide
@[simp] theorem f5_edge013 : {0, 1, 3} ∈ f5.edges := by decide
@[simp] theorem f5_edge234 : {2, 3, 4} ∈ f5.edges := by decide
@[simp] theorem k4Minus_edge012 : {0, 1, 2} ∈ k4Minus.edges := by decide
@[simp] theorem k4Minus_edge013 : {0, 1, 3} ∈ k4Minus.edges := by decide
@[simp] theorem k4Minus_edge023 : {0, 2, 3} ∈ k4Minus.edges := by decide

universe u
variable {V : Type u} [DecidableEq V]

def f5HomOfEdges (G : KGraph 3 V) (a b c d e : V)
    (habc : {a, b, c} ∈ G.edges) (habd : {a, b, d} ∈ G.edges)
    (hcde : {c, d, e} ∈ G.edges) : Hom f5 G where
  toFun := ![a, b, c, d, e]
  map_edge := by
    intro s hs
    simp only [f5, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using habc
    · simpa using habd
    · simpa using hcde

def k4MinusHomOfEdges (G : KGraph 3 V) (a b c d : V)
    (habc : {a, b, c} ∈ G.edges) (habd : {a, b, d} ∈ G.edges)
    (hacd : {a, c, d} ∈ G.edges) : Hom k4Minus G where
  toFun := ![a, b, c, d]
  map_edge := by
    intro s hs
    simp only [k4Minus, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using habc
    · simpa using habd
    · simpa using hacd

/-- The only possible collapse of F₅ produces this actual K₄⁻ image. -/
def f5ToK4Minus : Hom f5 k4Minus :=
  f5HomOfEdges k4Minus 0 1 2 3 0 (by decide) (by decide) (by decide)

theorem f5_hom_edges {G : KGraph 3 V} (f : Hom f5 G) :
    {f 0, f 1, f 2} ∈ G.edges ∧ {f 0, f 1, f 3} ∈ G.edges ∧
      {f 2, f 3, f 4} ∈ G.edges := by
  exact ⟨by simpa using f.map_edge _ f5_edge012,
    by simpa using f.map_edge _ f5_edge013,
    by simpa using f.map_edge _ f5_edge234⟩

theorem k4Minus_hom_edges {G : KGraph 3 V} (f : Hom k4Minus G) :
    {f 0, f 1, f 2} ∈ G.edges ∧ {f 0, f 1, f 3} ∈ G.edges ∧
      {f 0, f 2, f 3} ∈ G.edges := by
  exact ⟨by simpa using f.map_edge _ k4Minus_edge012,
    by simpa using f.map_edge _ k4Minus_edge013,
    by simpa using f.map_edge _ k4Minus_edge023⟩

/-- All vertex pairs of K₄⁻ lie in edges, so every homomorphism is injective. -/
theorem k4Minus_hom_injective {G : KGraph 3 V} (f : Hom k4Minus G) :
    Function.Injective f := by
  obtain ⟨h0, h1, h2⟩ := k4Minus_hom_edges f
  have d0 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h0)
  have d1 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h1)
  have d2 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h2)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A homomorphic F₅ image is an actual F₅ copy or an actual K₄⁻ copy. -/
theorem nonempty_hom_f5_iff_copies (G : KGraph 3 V) :
    Nonempty (Hom f5 G) ↔ Nonempty (Embedding f5 G) ∨ Nonempty (Embedding k4Minus G) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨h0, h1, h2⟩ := f5_hom_edges f
    by_cases he0 : f 4 = f 0
    · right
      let g := k4MinusHomOfEdges G (f 0) (f 1) (f 2) (f 3) h0 h1
        (by convert h2 using 1; ext x; simp [he0]; tauto)
      exact ⟨⟨g, k4Minus_hom_injective g⟩⟩
    · by_cases he1 : f 4 = f 1
      · right
        let g := k4MinusHomOfEdges G (f 1) (f 0) (f 2) (f 3)
          (by simpa only [Finset.insert_comm] using h0)
          (by simpa only [Finset.insert_comm] using h1)
          (by convert h2 using 1; ext x; simp [he1]; tauto)
        exact ⟨⟨g, k4Minus_hom_injective g⟩⟩
      · left
        refine ⟨⟨f, ?_⟩⟩
        have d0 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h0)
        have d1 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h1)
        have d2 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h2)
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    rcases h with h | h
    · obtain ⟨f⟩ := h
      exact ⟨f.toHom⟩
    · obtain ⟨f⟩ := h
      exact ⟨f.toHom.comp f5ToK4Minus⟩

theorem homFree_f5_iff_free_pair (G : KGraph 3 V) :
    G.HomFree f5 ↔ G.Free f5 ∧ G.Free k4Minus := by
  simp only [HomFree, Free, nonempty_hom_f5_iff_copies, not_or]

end SingletonTransfer.Constructions
