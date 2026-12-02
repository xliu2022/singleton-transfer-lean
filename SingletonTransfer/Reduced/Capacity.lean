module

public import SingletonTransfer.Reduced.Contraction
public import SingletonTransfer.Reduced.FixedCapacity
public import SingletonTransfer.Reduced.Restriction

/-!
# The palette-capacity upper bound for arbitrary reduced class sizes

Contraction chooses a common class size before the required number of
indices. The fixed-class Ramsey argument can then be applied without any
bound on the original class sizes. Reduced embeddings project through both
sampling and index restriction.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u v

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)]

/-- A bounded-order forbidden family gives an asymptotic capacity bound for
reduced graphs with arbitrary nonempty finite class sizes. -/
theorem eventually_density_le_capacity_of_size_bound
    (F : ∀ i, KGraph k (C i)) {q : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ q) (hk : 3 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ (R : ReducedGraph k (Fin n)) (d : ℝ),
      R.UniformDense d → FreeFamily F R →
        d ≤ Palette.deficientCapacity (Palette.FaceFamily.palette F) + ε := by
  obtain ⟨s, hs, hcontract⟩ := exists_contraction hk hε
  obtain ⟨m₀, hm₀⟩ := fixedClass_density_le_capacity_of_size_bound F
    (m := max k q) (fun i => (hsize i).trans (le_max_right _ _))
    (le_max_left _ _) s hs
  obtain ⟨N₀, hN₀⟩ := hcontract (max k m₀) (le_max_left _ _)
  refine ⟨N₀, ?_⟩
  intro n hn R d hR hfree
  obtain ⟨f, σ, hsample⟩ := hN₀ n hn R d hR
  have hsampleFree : FreeFamily F (ofConstituents
      (fun e => R.sampledConstituents σ (Face.map f.toEmbedding e)) hs) :=
    (hfree.sampled σ hs).restrictConstituents (R.sampledConstituents σ) hs f
  have hsampleDense : (ofConstituents
      (fun e => R.sampledConstituents σ (Face.map f.toEmbedding e)) hs).UniformDense
        (d - ε) := (ofConstituents_uniformDense_iff _ hs _).mpr hsample
  have hbound := hm₀ (max k m₀) (le_max_right _ _)
    (fun e => R.sampledConstituents σ (Face.map f.toEmbedding e)) (d - ε)
    hsampleDense hsampleFree
  linarith

/-- For every finite forbidden family, all sufficiently large free reduced
graphs have density at most the deficient palette capacity plus any fixed
positive error. The threshold is uniform in the original class sizes. -/
theorem eventually_density_le_capacity [Fintype ι]
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ (R : ReducedGraph k (Fin n)) (d : ℝ),
      R.UniformDense d → FreeFamily F R →
        d ≤ Palette.deficientCapacity (Palette.FaceFamily.palette F) + ε := by
  exact eventually_density_le_capacity_of_size_bound F
    (q := Finset.univ.sup (fun i => Fintype.card (C i)))
    (fun i => Finset.le_sup (f := fun i => Fintype.card (C i)) (Finset.mem_univ i))
    hk hε

/-- Any fixed positive gap above capacity forces a reduced embedding of
some forbidden member, with no restriction on the constituent class sizes. -/
theorem eventually_embeds_above_capacity [Fintype ι]
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ R : ReducedGraph k (Fin n),
      R.UniformDense (Palette.deficientCapacity (Palette.FaceFamily.palette F) + ε) →
        ∃ i, Nonempty (Embedding (F i) R) := by
  obtain ⟨N₀, hN₀⟩ := eventually_density_le_capacity F hk (half_pos hε)
  refine ⟨N₀, ?_⟩
  intro n hn R hR
  by_contra h
  have hfree : FreeFamily F R := fun i hi => h ⟨i, hi⟩
  have hbound := hN₀ n hn R _ hR hfree
  linarith

end SingletonTransfer.ReducedGraph
