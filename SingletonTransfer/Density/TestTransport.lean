module

public import SingletonTransfer.Hypergraph.OneFreeCoordinate
public import SingletonTransfer.Density.Test

/-! # Coordinate-test density under exact vertex relabelling -/

@[expose] public section

namespace SingletonTransfer

universe u v w z

namespace TestSystem

variable {k : ℕ} {V : Type u} {W : Type v}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem card_domain_pull_equiv {S : TestSystem k} (Q : Relations S W) (e : V ≃ W) :
    (domain S (Q.pull e)).card = (domain S Q).card := by
  apply Finset.card_bij (fun x _ => e ∘ x)
  · intro x hx
    exact (mem_domain_pull Q e x).mp hx
  · intro x _ y _ h
    funext i
    exact e.injective (congrFun h i)
  · intro y hy
    have he : e ∘ (e.symm ∘ y) = y := by funext i; simp
    refine ⟨e.symm ∘ y, ?_, he⟩
    · apply (mem_domain_pull Q e _).mpr
      rw [he]
      exact hy

theorem edgeCount_relabel_pull (G : KGraph k V) {S : TestSystem k}
    (Q : Relations S W) (e : V ≃ W) :
    edgeCount G S (Q.pull e) = edgeCount (G.relabel e) S Q := by
  apply Finset.card_bij (fun x _ => e ∘ x)
  · intro x hx
    obtain ⟨hxd, hxe⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨(mem_domain_pull Q e x).mp hxd, ?_⟩
    simpa only [KGraph.mem_toPalette, KGraph.tupleEdge_comp, KGraph.mem_edges_relabel]
      using hxe
  · intro x _ y _ h
    funext i
    exact e.injective (congrFun h i)
  · intro y hy
    obtain ⟨hyd, hye⟩ := Finset.mem_filter.mp hy
    have he : e ∘ (e.symm ∘ y) = y := by funext i; simp
    refine ⟨e.symm ∘ y, Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩
    · apply (mem_domain_pull Q e _).mpr
      simpa only [he] using hyd
    · have hye' : (e ∘ (e.symm ∘ y)) ∈ (G.relabel e).toPalette.tuples := by
        rw [he]
        exact hye
      simpa only [KGraph.mem_toPalette, KGraph.tupleEdge_comp, KGraph.mem_edges_relabel]
        using hye'

end TestSystem

namespace KGraph

variable {k : ℕ} {V : Type u} {W : Type v}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem TestDense.relabel {G : KGraph k V} {S : TestSystem k} {d η : ℝ}
    (hG : G.TestDense S d η) (e : V ≃ W) : (G.relabel e).TestDense S d η := by
  intro Q
  have h := hG (Q.pull e)
  rw [TestSystem.card_domain_pull_equiv Q e, TestSystem.edgeCount_relabel_pull G Q e,
    Fintype.card_congr e] at h
  exact h

end KGraph

namespace TestDensity

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- The asymptotic forcing statement is independent of the vertex type. -/
theorem eventually_embeds_on_finite {F : ∀ i, KGraph k (C i)} {S : TestSystem k}
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : density F S < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (V : Type w) [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
        ∀ G : KGraph k V, G.TestDense S d η →
          ∃ i, Nonempty (KGraph.Embedding (F i) G) := by
  obtain ⟨η, hη, N, hN⟩ := eventually_embeds hd0 hd1 h
  refine ⟨η, hη, N, ?_⟩
  intro V _ _ hn G hG
  let e := Fintype.equivFin V
  obtain ⟨i, ⟨f⟩⟩ := hN (Fintype.card V) hn (G.relabel e) (hG.relabel e)
  exact ⟨i, ⟨(G.relabelInverseEmbedding e).comp f⟩⟩

end TestDensity

end SingletonTransfer
