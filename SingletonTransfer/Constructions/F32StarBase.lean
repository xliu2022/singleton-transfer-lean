module

public import SingletonTransfer.Constructions.F32Stars
public import SingletonTransfer.Hypergraph.F32WeightedExtension

/-! The base of the double-star induction: three edges on four vertices
already force minimum-codegree threshold at most one third. -/

@[expose] public section

namespace SingletonTransfer.F32

open ThreeGraph
open scoped BigOperators

universe u
variable {V : Type u} [DecidableEq V]

theorem threeStar_embedding_of_edges (G : ThreeGraph V) {a b c d : V}
    (h1 : G.Edge a b c) (h2 : G.Edge a b d) (h3 : G.Edge a c d) :
    Nonempty (ThreeGraph.Embedding (star 1 3) G) := by
  let f : Fin 1 ⊕ Fin 3 → V := Sum.elim (fun _ => a) ![b,c,d]
  have hd1 := ThreeGraph.edge_distinct h1
  have hd2 := ThreeGraph.edge_distinct h2
  have hd3 := ThreeGraph.edge_distinct h3
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) he
    · fin_cases i; fin_cases j; rfl
    · fin_cases i; fin_cases j <;> simp_all [f]
    · fin_cases i <;> fin_cases j <;> simp_all [f]
    · fin_cases i <;> fin_cases j <;> simp_all [f]
  let S : StarWitness G 1 3 := {
    vertex := ⟨f,hf⟩
    edge := by
      intro x i j hij
      fin_cases x
      fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | simpa [f] using h1
      | simpa [f] using h2
      | simpa [f] using h3 }
  exact ⟨S.embedding⟩

theorem threeStar_free_pair_load {G : ThreeGraph V} (hG : G.Free (star 1 3))
    {a b c : V} (he : G.Edge a b c) (z : V) :
    (Finset.univ.filter fun i : Fin 3 =>
      G.Edge (![a,a,b] i) (![b,c,c] i) z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exact (hG (threeStar_embedding_of_edges G he hi' hj')).elim
  | exact (hG (threeStar_embedding_of_edges G he hj' hi')).elim
  | exact (hG (threeStar_embedding_of_edges G ((G.edge_swap_left _ _ _).mp he)
      ((G.edge_swap_left _ _ _).mp hi') hj')).elim
  | exact (hG (threeStar_embedding_of_edges G ((G.edge_swap_left _ _ _).mp he)
      ((G.edge_swap_left _ _ _).mp hj') hi')).elim
  | exact (hG (threeStar_embedding_of_edges G ((G.edge_rotate _ _ _).mpr he)
      ((G.edge_swap_left _ _ _).mp hi') ((G.edge_swap_left _ _ _).mp hj'))).elim
  | exact (hG (threeStar_embedding_of_edges G ((G.edge_rotate _ _ _).mpr he)
      ((G.edge_swap_left _ _ _).mp hj') ((G.edge_swap_left _ _ _).mp hi'))).elim

variable [Fintype V]

theorem threeStar_free_codegree {G : ThreeGraph V} (hG : G.Free (star 1 3))
    {a b c : V} (he : G.Edge a b c) {δ : ℝ} (hδ : G.HasMinCodegree δ) :
    3*δ ≤ Fintype.card V := by
  let p : Fin 3 → V × V := ![(a,b),(a,c),(b,c)]
  have hp : ∀ i, (p i).1 ≠ (p i).2 := by
    intro i; fin_cases i
    · exact (ThreeGraph.edge_distinct he).1
    · exact (ThreeGraph.edge_distinct he).2.1
    · exact (ThreeGraph.edge_distinct he).2.2
  have hh := weighted_extension_bound G p (fun _ => 1) hp (by intro i; norm_num)
    ∅ (C := 1) (by norm_num) hδ (by
      intro z _
      have h := threeStar_free_pair_load hG he z
      have h' : ((Finset.univ.filter fun i : Fin 3 =>
        G.Edge (![a,a,b] i) (![b,c,c] i) z).card : ℝ) ≤ 1 := by exact_mod_cast h
      have hp' : (fun i => G.Edge (p i).1 (p i).2 z) =
          (fun i : Fin 3 => G.Edge (![a,a,b] i) (![b,c,c] i) z) := by
        funext i; fin_cases i <;> rfl
      dsimp only [linkLoad]
      have hp'' (i : Fin 3) : G.Edge (p i).1 (p i).2 z =
          G.Edge (![a,a,b] i) (![b,c,c] i) z := congrFun hp' i
      simp_rw [hp'']
      simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero] using h')
  simpa [mul_comm] using hh

theorem threeStar_density_le : CodegreeDensity.density (star 1 3) ≤ (1/3:ℝ) := by
  apply CodegreeDensity.density_le (star_has_edge (by omega) (by omega))
  intro d hd
  by_contra h
  have hd' : 1/3 < d := lt_of_not_ge h
  obtain ⟨n,hn,G,hfree,hG⟩ := hd.2.2 2
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hcode := hG a b hab
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos : 0 < G.codegree a b := by
    have : 0 < d*(n:ℝ) := mul_pos (by linarith) hn'
    have : (0:ℝ) < G.codegree a b := lt_of_lt_of_le this hcode
    exact_mod_cast this
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hpos
  have hsum := threeStar_free_codegree hfree ((ThreeGraph.mem_neighbors _ _ _ _).mp hc) hG
  simp only [Fintype.card_fin] at hsum
  nlinarith

end SingletonTransfer.F32
