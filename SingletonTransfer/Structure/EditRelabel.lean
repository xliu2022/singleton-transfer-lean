module

public import SingletonTransfer.Structure.EditRootRecovery

/-!
# Transporting pair degrees and root partitions

An edit-optimal permutation transports the graph, its pair-degree gap,
and its data/root partition together.  These identities allow the finite
recovery estimate to be applied after the optimal vertex matching.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v} {I : Type w}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [Fintype W] in
theorem pairEdges_relabel (G : KGraph k V) (e : V ≃ W) (x y : V) :
    pairEdges (G.relabel e) (e x) (e y) =
      (pairEdges G x y).image (fun s => s.image e) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hs, hx, hy, hxy⟩ := (mem_pairEdges _ _ _ _).mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨t, (mem_pairEdges _ _ _ _).mpr ⟨ht, ?_, ?_, ?_⟩, rfl⟩
    · simpa using hx
    · simpa using hy
    · exact fun h => hxy (congrArg e h)
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ht, hx, hy, hxy⟩ := (mem_pairEdges _ _ _ _).mp ht
    exact (mem_pairEdges _ _ _ _).mpr
      ⟨(mem_edges_relabel G e t).mpr ht,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_image.mpr ⟨y, hy, rfl⟩,
        fun h => hxy (e.injective h)⟩

omit [Fintype V] [Fintype W] in
theorem pairCodegree_relabel (G : KGraph k V) (e : V ≃ W) (x y : V) :
    pairCodegree (G.relabel e) (e x) (e y) = pairCodegree G x y := by
  simp only [pairCodegree, pairEdges_relabel,
    Finset.card_image_of_injective _ (Finset.image_injective e.injective)]

theorem normalizedPairDegree_relabel (G : KGraph k V) (e : V ≃ W) (x y : V) :
    normalizedPairDegree (G.relabel e) (e x) (e y) = normalizedPairDegree G x y := by
  simp only [normalizedPairDegree, pairCodegree_relabel, Fintype.card_congr e]

omit [DecidableEq V] in
theorem dataRegion_relabel (label : V → Option I) (e : V ≃ W) :
    dataRegion (label ∘ e.symm) = (dataRegion label).image e := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [Function.comp_def]

theorem rootRow_relabel (label : V → Option I) (e : V ≃ W) (x : V) :
    rootRow (label ∘ e.symm) (e x) = (rootRow label x).image e := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  simp [Function.comp_def]

theorem HasPairDegreeGap.relabel {G : KGraph k V} {label : V → Option I} {δ : ℝ}
    (h : HasPairDegreeGap G label δ) (e : V ≃ W) :
    HasPairDegreeGap (G.relabel e) (label ∘ e.symm) δ := by
  constructor
  · intro x y hy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [normalizedPairDegree_relabel]
    apply h.1 x y
    simpa [rootRow_relabel] using hy
  · intro x y hxy hy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [normalizedPairDegree_relabel]
    apply h.2 x y (fun h => hxy (congrArg e h))
    simpa [rootRow_relabel] using hy

theorem rootRow_lower_relabel (label : V → Option I) (e : V ≃ W) (M : ℕ)
    (h : ∀ x, x ∉ dataRegion label → M ≤ (rootRow label x).card) :
    ∀ x, x ∉ dataRegion (label ∘ e.symm) → M ≤ (rootRow (label ∘ e.symm) x).card := by
  intro x hx
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [rootRow_relabel, Finset.card_image_of_injective _ e.injective]
  apply h x
  simpa [dataRegion_relabel] using hx

end SingletonTransfer.KGraph
