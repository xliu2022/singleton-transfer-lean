module

public import SingletonTransfer.Hypergraph.F32IndependentNeighborhoods
public import Mathlib.Data.Finset.Powerset

/-! The four-clique and its six-vertex two-pair blow-up. The twenty
three-pair extension certificates are checked by the Lean kernel. -/

@[expose] public section

namespace SingletonTransfer.F32

open ThreeGraph

def cliqueFour : ThreeGraph (Fin 4) where
  edges := {{0,1,2},{0,1,3},{0,2,3},{1,2,3}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

theorem cliqueFour_has_edge : cliqueFour.edges.Nonempty := by decide

def doubleCliqueFour : ThreeGraph (Fin 6) where
  edges := {{0,1,2},{0,1,3},{0,1,4},{0,1,5},
    {0,2,4},{0,2,5},{0,3,4},{0,3,5},{1,2,4},{1,2,5},{1,3,4},{1,3,5}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem doubleCliqueFour_has_edge : doubleCliqueFour.edges.Nonempty := by decide

def collapseDoubleClique : KGraph.Hom doubleCliqueFour.toKGraph cliqueFour.toKGraph where
  toFun := ![0,1,2,2,3,3]
  map_edge := by decide

universe u
variable {V : Type u} [DecidableEq V]

theorem cliqueFour_embedding_of_edges (G : ThreeGraph V) {a b c d : V}
    (h1 : G.Edge a b c) (h2 : G.Edge a b d)
    (h3 : G.Edge a c d) (h4 : G.Edge b c d) :
    Nonempty (ThreeGraph.Embedding cliqueFour G) := by
  let f : Fin 4 → V := ![a,b,c,d]
  have hd1 := ThreeGraph.edge_distinct h1
  have hd2 := ThreeGraph.edge_distinct h2
  have hd3 := ThreeGraph.edge_distinct h3
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let g : KGraph.Embedding cliqueFour.toKGraph G.toKGraph := {
    toFun := f
    injective := hf
    map_edge := by
      intro e he
      change e ∈ cliqueFour.edges at he
      simp only [cliqueFour, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simpa [f, ThreeGraph.Edge] using h1
      · simpa [f, ThreeGraph.Edge] using h2
      · simpa [f, ThreeGraph.Edge] using h3
      · simpa [f, ThreeGraph.Edge] using h4 }
  exact ⟨g.toThreeGraph⟩

theorem free_cliqueFour_edge_exclusion {G : ThreeGraph V}
    (hG : G.Free cliqueFour) {a b c d : V}
    (h1 : G.Edge a b c) (h2 : G.Edge a b d) (h3 : G.Edge a c d) :
    ¬ G.Edge b c d := fun h4 => hG (cliqueFour_embedding_of_edges G h1 h2 h3 h4)

def cliquePairs : Fin 6 → Fin 6 × Fin 6 :=
  ![(0,2),(0,4),(1,2),(1,4),(2,3),(4,5)]

def cliqueExtensionEdges (t : Finset (Fin 6)) : Finset (Finset (Fin 7)) :=
  doubleCliqueFour.edges.image (fun e => e.image Fin.castSucc) ∪
    t.image (fun i => {Fin.castSucc (cliquePairs i).1,
      Fin.castSucc (cliquePairs i).2, Fin.last 6})

def cliqueCertificate (t : Finset (Fin 6)) : Fin 5 → Fin 7 :=
  if t = {0,1,2} then ![0,4,1,2,6] else
  if t = {0,1,3} then ![0,2,1,4,6] else
  if t = {0,1,4} then ![0,4,2,3,6] else
  if t = {0,1,5} then ![0,2,4,5,6] else
  if t = {0,2,3} then ![0,2,1,4,6] else
  if t = {0,2,4} then ![2,6,0,1,3] else
  if t = {0,2,5} then ![0,2,4,5,6] else
  if t = {0,3,4} then ![0,2,1,4,6] else
  if t = {0,3,5} then ![0,2,1,4,6] else
  if t = {0,4,5} then ![0,2,4,5,6] else
  if t = {1,2,3} then ![0,4,1,2,6] else
  if t = {1,2,4} then ![0,4,1,2,6] else
  if t = {1,2,5} then ![0,4,1,2,6] else
  if t = {1,3,4} then ![0,4,2,3,6] else
  if t = {1,3,5} then ![4,6,0,1,5] else
  if t = {1,4,5} then ![0,4,2,3,6] else
  if t = {2,3,4} then ![1,4,2,3,6] else
  if t = {2,3,5} then ![1,2,4,5,6] else
  if t = {2,4,5} then ![1,2,4,5,6] else
  if t = {3,4,5} then ![1,4,2,3,6] else
  ![0,1,2,3,4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem cliqueCertificate_valid : ∀ t : Finset (Fin 6), t.card = 3 →
    ∀ e ∈ Direct.f32.edges, e.image (cliqueCertificate t) ∈ cliqueExtensionEdges t := by
  decide

theorem doubleClique_link_card_le_two {G : ThreeGraph V}
    (hG : G.Free Direct.f32) (f : ThreeGraph.Embedding doubleCliqueFour G) (z : V) :
    (Finset.univ.filter (fun i : Fin 6 =>
      G.Edge (f (cliquePairs i).1) (f (cliquePairs i).2) z)).card ≤ 2 := by
  classical
  let L := Finset.univ.filter (fun i : Fin 6 =>
    G.Edge (f (cliquePairs i).1) (f (cliquePairs i).2) z)
  change L.card ≤ 2
  by_contra hcard
  obtain ⟨t,ht,hct⟩ := Finset.exists_subset_card_eq (show 3 ≤ L.card by omega)
  let φ : Fin 7 → V := Fin.lastCases z f
  have hφ : ∀ e ∈ cliqueExtensionEdges t, e.image φ ∈ G.edges := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨s,hs,hse⟩ := Finset.mem_image.mp he
      subst e
      simpa [φ, Finset.image_image, Function.comp_def] using f.map_mem_edges hs
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have hi' := (Finset.mem_filter.mp (ht hi)).2
      simpa only [Finset.image_insert, Finset.image_singleton, φ,
        Fin.lastCases_castSucc, Fin.lastCases_last, ThreeGraph.Edge] using hi'
  let g := φ ∘ cliqueCertificate t
  have hE {a b c : Fin 5} (he : Direct.f32.Edge a b c) : G.Edge (g a) (g b) (g c) := by
    have hh := hφ _ (cliqueCertificate_valid t hct _ he)
    simpa [ThreeGraph.Edge, g, Finset.image_image] using hh
  exact hG (ThreeGraph.f32_embedding_of_edges G
    (hE (show Direct.f32.Edge 0 1 2 by decide))
    (hE (show Direct.f32.Edge 0 1 3 by decide))
    (hE (show Direct.f32.Edge 0 1 4 by decide))
    (hE (show Direct.f32.Edge 2 3 4 by decide)))

end SingletonTransfer.F32
