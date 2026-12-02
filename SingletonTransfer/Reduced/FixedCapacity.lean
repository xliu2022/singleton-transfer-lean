module

public import SingletonTransfer.Reduced.Palette
public import SingletonTransfer.Palette.ClassCapacity

/-!
# Capacity bounds with a fixed reduced class size

Ramsey homogenization converts a sufficiently large reduced graph with a
fixed class size into one palette. Avoidance of every forbidden graph makes
that palette deficient in every vertex order, and its Lagrangian bounds the
original constituent density.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u v

variable {k s m n : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)]

/-- A homogeneous palette inside a reduced graph avoiding the forbidden
family is deficient, provided the copy fits every forbidden vertex set. -/
theorem deficient_of_homogeneous_freeFamily
    (F : ∀ i, KGraph k (C i)) (hsize : ∀ i, Fintype.card (C i) ≤ m)
    (B : Face k (Fin n) → Palette k (Fin s)) (hs : 0 < s)
    (hfree : FreeFamily F (ofConstituents B hs))
    (f : Fin m ↪o Fin n) (P : Palette k (Fin s))
    (hP : ∀ e, B (Face.map f.toEmbedding e) = P) :
    Palette.Deficient (Palette.FaceFamily.palette F) P := by
  apply (Palette.FaceFamily.deficient_iff_no_colouring_any_order F P).mpr
  intro i o hχ
  let : LinearOrder (C i) := o
  obtain ⟨χ⟩ := hχ
  let g : C i ↪o Fin m :=
    (Fintype.orderIsoFinOfCardEq (C i) rfl).symm.toOrderEmbedding.trans
      (Fin.castLEOrderEmb (hsize i))
  apply hfree i
  refine ⟨embeddingOfHomogeneousColouring B hs χ (g.trans f) ?_⟩
  intro e
  exact Face.map_comp g.toEmbedding f.toEmbedding e ▸ hP (Face.map g.toEmbedding e)

/-- At each fixed class size, all sufficiently large reduced graphs free of
a family with bounded vertex orders have density at most its palette capacity.
The index threshold is independent of the real density parameter. -/
theorem fixedClass_density_le_capacity_of_size_bound
    (F : ∀ i, KGraph k (C i)) {m : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ m) (hk : k ≤ m)
    (s : ℕ) (hs : 0 < s) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∀ B : Face k (Fin n) → Palette k (Fin s), ∀ d : ℝ,
      (ofConstituents B hs).UniformDense d →
      FreeFamily F (ofConstituents B hs) →
      d ≤ Palette.deficientCapacity (Palette.FaceFamily.palette F) := by
  obtain ⟨n₀, hn₀⟩ := ReducedConstituents.exists_homogeneous_dense k m s hk hs
  refine ⟨n₀, ?_⟩
  intro n hn B d hB hfree
  have hB' := (ofConstituents_uniformDense_iff B hs d).mp hB
  obtain ⟨f, P, hP, _, hlag⟩ := hn₀ n hn B d hB'
  exact hlag.trans (Palette.lagrangian_le_deficientCapacity
    (deficient_of_homogeneous_freeFamily F hsize B hs hfree f P hP))

/-- The fixed-class capacity bound for every finite forbidden family. -/
theorem fixedClass_density_le_capacity [Fintype ι]
    (F : ∀ i, KGraph k (C i)) (s : ℕ) (hs : 0 < s) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∀ B : Face k (Fin n) → Palette k (Fin s), ∀ d : ℝ,
      (ofConstituents B hs).UniformDense d →
      FreeFamily F (ofConstituents B hs) →
      d ≤ Palette.deficientCapacity (Palette.FaceFamily.palette F) := by
  apply fixedClass_density_le_capacity_of_size_bound F
    (m := max k (Finset.univ.sup (fun i => Fintype.card (C i))))
    (fun i => (Finset.le_sup (f := fun i => Fintype.card (C i))
      (Finset.mem_univ i)).trans (le_max_right _ _))
    (le_max_left _ _) s hs

/-- A density strictly above palette capacity forces a reduced embedding
of some forbidden member at each fixed class size. -/
theorem fixedClass_eventually_embeds [Fintype ι]
    (F : ∀ i, KGraph k (C i)) (s : ℕ) (hs : 0 < s) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∀ B : Face k (Fin n) → Palette k (Fin s), ∀ d : ℝ,
      Palette.deficientCapacity (Palette.FaceFamily.palette F) < d →
      (ofConstituents B hs).UniformDense d →
      ∃ i, Nonempty (Embedding (F i) (ofConstituents B hs)) := by
  obtain ⟨n₀, hn₀⟩ := fixedClass_density_le_capacity F s hs
  refine ⟨n₀, ?_⟩
  intro n hn B d hd hB
  by_contra h
  have hfree : FreeFamily F (ofConstituents B hs) := fun i hi => h ⟨i, hi⟩
  exact (not_le_of_gt hd) (hn₀ n hn B d hB hfree)

end SingletonTransfer.ReducedGraph
