module

public import SingletonTransfer.Hypergraph.TestSystem

/-!
# Unordered cliques and their coordinate tests

For an `r`-graph `L`, a clique is a set all of whose `r`-subsets are edges
of `L`. The corresponding coordinate tests allow repetitions in their
ambient domain, while each ordered edge remains injective. The exact edge
count therefore differs from the unordered count by the factor `k!`.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u

variable {k r : ℕ} {V : Type u}

/-- Every `r`-subset of the given vertex set is an edge of `L`. -/
def IsClique (L : KGraph r V) (e : Finset V) : Prop :=
  ∀ s : Finset V, s ⊆ e → s.card = r → s ∈ L.edges

theorem IsClique.mono {L : KGraph r V} {e f : Finset V}
    (he : L.IsClique e) (hfe : f ⊆ e) : L.IsClique f :=
  fun s hs hcard => he s (hs.trans hfe) hcard

variable [Fintype V] [DecidableEq V]

instance (L : KGraph r V) (e : Finset V) : Decidable (L.IsClique e) := by
  unfold IsClique
  infer_instance

/-- The actual `k`-graph consisting of all `k`-cliques of `L`. -/
def cliqueGraph (L : KGraph r V) (k : ℕ) : KGraph k V where
  edges := (Finset.univ.powersetCard k).filter L.IsClique
  uniform := by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

@[simp] theorem mem_cliqueGraph {L : KGraph r V} {e : Finset V} :
    e ∈ (L.cliqueGraph k).edges ↔ e.card = k ∧ L.IsClique e := by
  simp only [cliqueGraph, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]

/-- Keep exactly the edges of `G` that are also cliques of the lower graph. -/
def cliqueRestriction (G : KGraph k V) (L : KGraph r V) : KGraph k V where
  edges := G.edges.filter L.IsClique
  uniform := fun e he => G.uniform e (Finset.mem_filter.mp he).1

omit [Fintype V] in
@[simp] theorem mem_cliqueRestriction {G : KGraph k V} {L : KGraph r V}
    {e : Finset V} : e ∈ (G.cliqueRestriction L).edges ↔ e ∈ G.edges ∧ L.IsClique e :=
  Finset.mem_filter

theorem cliqueRestriction_edges (G : KGraph k V) (L : KGraph r V) :
    (G.cliqueRestriction L).edges = G.edges ∩ (L.cliqueGraph k).edges := by
  ext e
  simp only [mem_cliqueRestriction, Finset.mem_inter, mem_cliqueGraph]
  exact ⟨fun h => ⟨h.1, G.uniform e h.1, h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

/-- On every tested coordinate set, require its image to be an edge of `L`. -/
def cliqueTests (L : KGraph r V) (k : ℕ) :
    TestSystem.Relations (TestSystem.layer k r) V :=
  fun _U => Finset.univ.filter fun y => Finset.univ.image y ∈ L.edges

omit [Fintype V] in
theorem image_restrict_coordinates (x : Fin k → V) (U : Finset (Fin k)) :
    (Finset.univ.image (fun i : U => x i.val)) = U.image x := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists,
    exists_prop]

@[simp] theorem mem_cliqueTests (L : KGraph r V) (k : ℕ)
    (U : TestSystem.layer k r) (x : Fin k → V) :
    (fun i : U.val => x i.val) ∈ L.cliqueTests k U ↔ U.val.image x ∈ L.edges := by
  simp only [cliqueTests, Finset.mem_filter, Finset.mem_univ, true_and,
    image_restrict_coordinates]

/-- For injective tuples, satisfying all coordinate tests is exactly being
an ordering of a clique. No restriction on `r` or `k` is necessary. -/
theorem mem_cliqueTests_domain_iff (L : KGraph r V) (x : Fin k → V)
    (hx : Function.Injective x) :
    x ∈ TestSystem.domain (TestSystem.layer k r) (L.cliqueTests k) ↔
      L.IsClique (tupleEdge x) := by
  rw [TestSystem.mem_domain]
  simp only [mem_cliqueTests]
  constructor
  · intro h s hs hcard
    let U : Finset (Fin k) := Finset.univ.filter fun i => x i ∈ s
    have himage : U.image x = s := by
      ext v
      constructor
      · rintro hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      · intro hv
        obtain ⟨i, rfl⟩ := mem_tupleEdge.mp (hs hv)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hU : U.card = r := by
      rw [← Finset.card_image_of_injective U hx, himage, hcard]
    simpa only [himage] using h ⟨U, TestSystem.mem_layer.mpr hU⟩
  · intro h U
    apply h (U.val.image x)
    · exact Finset.image_subset_image (Finset.subset_univ U.val)
    · rw [Finset.card_image_of_injective U.val hx]
      exact TestSystem.mem_layer.mp U.property

/-- The injective part of the test domain is the complete ordered clique
relation. The full domain can contain additional repeated tuples. -/
theorem cliqueGraph_toPalette (L : KGraph r V) (k : ℕ) :
    (L.cliqueGraph k).toPalette.tuples =
      (TestSystem.domain (TestSystem.layer k r) (L.cliqueTests k)).filter
        Function.Injective := by
  ext x
  simp only [mem_toPalette, mem_cliqueGraph, Finset.mem_filter]
  constructor
  · intro h
    have hx : Function.Injective x := injective_of_tupleEdge_card h.1
    exact ⟨(L.mem_cliqueTests_domain_iff x hx).mpr h.2, hx⟩
  · intro h
    exact ⟨tupleEdge_card x h.2, (L.mem_cliqueTests_domain_iff x h.2).mp h.1⟩

/-- Ordered edges satisfying the tests are precisely the orderings of
the actual edge/clique intersection. -/
theorem cliqueRestriction_toPalette (G : KGraph k V) (L : KGraph r V) :
    (G.cliqueRestriction L).toPalette.tuples =
      (TestSystem.domain (TestSystem.layer k r) (L.cliqueTests k)).filter
        (fun x => x ∈ G.toPalette.tuples) := by
  ext x
  simp only [mem_toPalette, mem_cliqueRestriction, Finset.mem_filter]
  constructor
  · intro h
    have hx : Function.Injective x := injective_of_tupleEdge_card (G.uniform _ h.1)
    exact ⟨(L.mem_cliqueTests_domain_iff x hx).mpr h.2, h.1⟩
  · intro h
    have hx : Function.Injective x := injective_of_tupleEdge_card (G.uniform _ h.2)
    exact ⟨h.2, (L.mem_cliqueTests_domain_iff x hx).mp h.1⟩

/-- The coordinate-test edge count has the exact factorial normalization. -/
theorem edgeCount_cliqueTests (G : KGraph k V) (L : KGraph r V) :
    TestSystem.edgeCount G (TestSystem.layer k r) (L.cliqueTests k) =
      k.factorial * (G.cliqueRestriction L).edges.card := by
  rw [TestSystem.edgeCount, ← cliqueRestriction_toPalette, card_toPalette]

/-- Every unordered clique contributes all of its `k!` distinct orderings
to the full test domain. -/
theorem factorial_mul_clique_card_le_domain (L : KGraph r V) (k : ℕ) :
    k.factorial * (L.cliqueGraph k).edges.card ≤
      (TestSystem.domain (TestSystem.layer k r) (L.cliqueTests k)).card := by
  rw [← card_toPalette, cliqueGraph_toPalette]
  exact Finset.card_filter_le _ _

end SingletonTransfer.KGraph
