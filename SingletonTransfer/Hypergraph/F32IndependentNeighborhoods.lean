module

public import SingletonTransfer.Hypergraph.ThreeGraphCodegreeEquivalence
public import SingletonTransfer.Constructions.DirectExamples
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! The literal five-vertex forbidden graph is equivalent to independent
pair neighbourhoods. No induced-copy or distinctness assumption is hidden. -/

@[expose] public section

namespace SingletonTransfer.ThreeGraph

universe u
variable {V : Type u} [DecidableEq V]

theorem f32_embedding_of_edges (G : ThreeGraph V) {a b c d e : V}
    (hc : G.Edge a b c) (hd : G.Edge a b d) (he : G.Edge a b e)
    (ht : G.Edge c d e) : Nonempty (Embedding Direct.f32 G) := by
  let f : Fin 5 → V := ![a,b,c,d,e]
  have h1 := edge_distinct hc
  have h2 := edge_distinct hd
  have h3 := edge_distinct he
  have h4 := edge_distinct ht
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let g : KGraph.Embedding Direct.f32.toKGraph G.toKGraph := {
    toFun := f
    injective := hf
    map_edge := by
      intro s hs
      change s ∈ Direct.f32.edges at hs
      simp only [Direct.f32, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · simpa [f, ThreeGraph.Edge] using hc
      · simpa [f, ThreeGraph.Edge] using hd
      · simpa [f, ThreeGraph.Edge] using he
      · simpa [f, ThreeGraph.Edge] using ht }
  exact ⟨g.toThreeGraph⟩

theorem Free.independent_neighborhoods {G : ThreeGraph V} (hG : G.Free Direct.f32)
    {a b c d e : V} (hc : G.Edge a b c) (hd : G.Edge a b d)
    (he : G.Edge a b e) : ¬ G.Edge c d e :=
  fun ht => hG (f32_embedding_of_edges G hc hd he ht)

theorem free_f32_iff (G : ThreeGraph V) :
    G.Free Direct.f32 ↔ ∀ a b c d e,
      G.Edge a b c → G.Edge a b d → G.Edge a b e → ¬ G.Edge c d e := by
  constructor
  · intro h _ _ _ _ _
    exact h.independent_neighborhoods
  · intro h ⟨f⟩
    have hc : Direct.f32.Edge 0 1 2 := by decide
    have hd : Direct.f32.Edge 0 1 3 := by decide
    have he : Direct.f32.Edge 0 1 4 := by decide
    have ht : Direct.f32.Edge 2 3 4 := by decide
    exact h (f 0) (f 1) (f 2) (f 3) (f 4)
      (f.map_edge hc) (f.map_edge hd) (f.map_edge he) (f.map_edge ht)

end SingletonTransfer.ThreeGraph
