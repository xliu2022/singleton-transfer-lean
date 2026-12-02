module

public import SingletonTransfer.Density.Ordinary
public import SingletonTransfer.Hypergraph.CloneDensity
public import SingletonTransfer.Palette.ClassCapacity

/-!
# Lagrangian lower bounds for ordinary Turán density

Actual finite clones of a homomorphism-free graph remain free of every
forbidden embedding. Independent sampling realizes every smaller weighted
density on arbitrarily many vertices, with the usual binomial normalization.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem toPalette_tuples_nonempty {G : KGraph k V} (hG : G.edges.Nonempty) :
    G.toPalette.tuples.Nonempty := by
  obtain ⟨e, he⟩ := hG
  obtain ⟨t, ht, _⟩ := (G.mem_edges_iff e).mp he
  exact ⟨t, ht⟩

end SingletonTransfer.KGraph

namespace SingletonTransfer.OrdinaryDensity

open KGraph Palette

universe u v w
variable {k : ℕ} {ι : Type u} {C : ι → Type v} [∀ i, DecidableEq (C i)]
  {V : Type w} [Fintype V] [DecidableEq V]

omit [∀ i, DecidableEq (C i)] in
/-- A strict weighted lower bound is realized by actual free hosts of
arbitrarily large prescribed order. -/
theorem realizable_of_lt_weightedValue {F : ∀ i, KGraph k (C i)}
    (G : KGraph k V) (hG : HomFreeFamily F G) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) {a : ℝ} (ha : a < weightedValue G.toPalette μ) :
    realizable F a := by
  intro N
  let n := max N (max k 1)
  have hn : 0 < n := by omega
  have hkn : k ≤ n := by omega
  obtain ⟨x, hx⟩ := G.exists_clone_density_gt hμ ha hn hkn
  refine ⟨n, le_max_left _ _, G.clone x, ?_, hx.le⟩
  exact fun i => ((hG i).precomp (G.cloneProjection x)).free

omit [∀ i, DecidableEq (C i)] in
/-- Every homomorphism-free finite graph contributes its full Lagrangian
to the ordinary Turán density lower bound. -/
theorem lagrangian_le_density_of_homFree {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (G : KGraph k V) (hG : HomFreeFamily F G) :
    lagrangian G.toPalette ≤ density F := by
  apply Palette.lagrangian_le _ (density_nonneg hF)
  intro μ hμ
  exact le_density_of_realizable_lt hF (weightedValue_le_one _ hμ)
    (fun _ ha => realizable_of_lt_weightedValue G hG hμ ha)

omit [Fintype V] [DecidableEq V] in
/-- The ordinary deficient-class capacity is a lower bound on the usual
embedding-free Turán density, using actual simple graph clones. -/
theorem ordinaryDeficientCapacity_le_density [∀ i, Fintype (C i)]
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) :
    ordinaryDeficientCapacity (fun i => (F i).toPalette) ≤ density F := by
  classical
  apply FinitePalette.capacity_le
    (ordinaryDeficientModels_nonempty (fun i => (F i).toPalette)
      (fun i => toPalette_tuples_nonempty (hF i)))
  intro P hP
  let G := P.palette.toKGraph hP.2.1
  have hEq : G.toPalette = P.palette := toKGraph_toPalette hP.2.1 hP.2.2
  have hfree : HomFreeFamily F G :=
    (homFreeFamily_iff_deficient F G).mpr (by simpa [hEq] using hP.1)
  simpa only [hEq] using lagrangian_le_density_of_homFree hF G hfree

end SingletonTransfer.OrdinaryDensity
