module

public import SingletonTransfer.Density.TestHomomorphism
public import SingletonTransfer.Density.TestFamilyTransport
public import SingletonTransfer.Hypergraph.CategoricalProduct

/-! # Actual categorical products inherit the forbidden family's test-density bound -/

@[expose] public section

namespace SingletonTransfer

universe u v w

namespace KGraph

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem pi_edges_nonempty (G : ∀ i, KGraph k (V i)) (hG : ∀ i, (G i).edges.Nonempty) :
    (pi G).edges.Nonempty := by
  classical
  choose e he using hG
  let t : Fin k → ∀ i, V i := fun j i => enumerate (e i) ((G i).uniform _ (he i)) j
  refine ⟨tupleEdge t, (mem_tupleEdge_pi G t).mpr ?_⟩
  intro i
  change tupleEdge (enumerate (e i) ((G i).uniform _ (he i))) ∈ (G i).edges
  rw [tupleEdge_enumerate]
  exact he i

end KGraph

namespace TestDensity

open KGraph

variable {k : ℕ} {I : Type u} [Fintype I]
  {C : I → Type v} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem singleton_density_le_of_arbitrary_homs
    (F : ∀ i, KGraph k (C i)) {V : Type w} [Fintype V] [DecidableEq V]
    (H : KGraph k V) (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
    (hH : H.edges.Nonempty) (hmap : ∀ i, Nonempty (Hom H (F i))) (S : TestSystem k) :
    density (fun _ : Unit => H) S ≤ density F S := by
  classical
  have h := singleton_density_le_of_homs
    (fun i => (F i).relabel (Fintype.equivFin (C i))) H hk
    (fun i => (hF i).image _) hH
    (fun i => ⟨((F i).relabelEmbedding (Fintype.equivFin (C i))).toHom.comp
      (Classical.choice (hmap i))⟩) S
  rw [density_relabel_source_eq] at h
  exact h

theorem density_pi_le_family [DecidableEq I] [Nonempty I]
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
    (S : TestSystem k) : density (fun _ : Unit => pi F) S ≤ density F S :=
  singleton_density_le_of_arbitrary_homs F (pi F) hk hF (pi_edges_nonempty F hF)
    (fun i => ⟨piProjection F i⟩) S

end TestDensity
end SingletonTransfer
