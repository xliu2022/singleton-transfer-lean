module

public import SingletonTransfer.Theorems.ThreeTestSystemTransfer
public import SingletonTransfer.Theorems.UniformTransfer

/-!
# Proofs of the two density transformations

The public predicates give the same finite counts and suprema as the proof
library. Each output is an executable construction on finite ordinals.
-/

@[expose] public section

namespace SingletonTransfer

namespace Registry

/-- A collection of sets of tested coordinate positions. -/
abbrev Tests (k : ℕ) := Finset (Finset (Fin k))

/-- A family indexed by I, with vertex set Fin (v i) for each member i. -/
abbrev Family (k : ℕ) {I : Type} (v : I → ℕ) := (i : I) → KGraph k (Fin (v i))

/-- A finite labelled output graph together with its number of vertices. -/
abbrev Output (k : ℕ) := Σ n : ℕ, KGraph k (Fin n)

/-- The host contains no injective edge-preserving copy of any forbidden graph. -/
def Avoids {k n : ℕ} {I : Type} {v : I → ℕ} (F : Family k v) (G : KGraph k (Fin n)) : Prop :=
  ∀ i, ¬ ∃ f : Fin (v i) ↪ Fin n, ∀ e ∈ (F i).edges, e.image f ∈ G.edges

/-- All ordered tuples that meet the prescribed relation on each tested set. -/
def domain {k n : ℕ} (S : Tests k) (Q : ∀ U : S, Finset (U.val → Fin n)) :
    Finset (Fin k → Fin n) :=
  Finset.univ.filter fun x => ∀ U : S, (fun j : U.val => x j.val) ∈ Q U

/-- Ordered edges have density at least d inside each test domain, with error η n^k. -/
def Dense {k n : ℕ} (G : KGraph k (Fin n)) (S : Tests k) (d η : ℝ) : Prop :=
  ∀ Q : ∀ U : S, Finset (U.val → Fin n),
    d * (domain S Q).card - η * (n : ℝ) ^ k ≤
      ((domain S Q).filter fun x => Finset.univ.image x ∈ G.edges).card

/-- Supremum of the test densities realizable to every positive tolerance by
arbitrarily large forbidden-free hosts. The empty test gives ordinary Turán density. -/
noncomputable def testDensity {k : ℕ} {I : Type} {v : I → ℕ}
    (F : Family k v) (S : Tests k) : ℝ :=
  sSup {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ ∀ η : ℝ, 0 < η → ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n), Avoids F G ∧ Dense G S d η}

/-- Supremal normalized minimum codegree among arbitrarily large forbidden-free hosts.
Each (k−1)-set must have at least d n distinct one-vertex completions. -/
noncomputable def codegreeDensity {k : ℕ} {I : Type} {v : I → ℕ} (F : Family k v) : ℝ :=
  sSup {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n),
    Avoids F G ∧ ∀ e : Finset (Fin n), e.card + 1 = k →
      d * n ≤ (Finset.univ.filter fun x => insert x e ∈ G.edges).card}

/-- The entire layer of coordinate sets of size k−2. -/
def layer (k : ℕ) : Tests k := Finset.univ.powersetCard (k - 2)

/-- The vertex and complementary ordered-pair tests in rank three. -/
def vertexPair : Tests 3 := {{0}, {1, 2}}

/-- The two ordered-pair tests sharing coordinate zero in rank three. -/
def cherry : Tests 3 := {{0, 1}, {0, 2}}

/-- The transform Φ, maximizing the manuscript's polynomial over the unit interval. -/
noncomputable def polynomial (q k : ℕ) (a : ℝ) : ℝ :=
  sSup ((fun s : ℝ =>
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (q.descFactorial j : ℝ) / (q : ℝ)^j *
      s^j * (1 - s)^(k - j)) - (1 - a) * (1 - s)^k) '' Set.Icc 0 1)

/-- The rational transform Ψ. -/
noncomputable def rational (q : ℕ) (a : ℝ) : ℝ := 1 - (1 - a) / (1 + (q : ℝ) * (1 - a))

private theorem avoids_iff {k n : ℕ} {I : Type} {v : I → ℕ} (F : Family k v)
    (G : KGraph k (Fin n)) : Avoids F G ↔ KGraph.FreeFamily F G := by
  constructor
  · intro h i ⟨f⟩
    exact h i ⟨⟨f.toFun, f.injective⟩, f.map_edge⟩
  · intro h i ⟨f, hf⟩
    exact h i ⟨⟨⟨f, hf⟩, f.injective⟩⟩

private theorem dense_iff {k n : ℕ} (G : KGraph k (Fin n)) (S : Tests k) (d η : ℝ) :
    Dense G S d η ↔ G.TestDense S d η := by
  have count (Q : TestSystem.Relations S (Fin n)) : TestSystem.edgeCount G S Q =
      ((domain S Q).filter fun x => Finset.univ.image x ∈ G.edges).card := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro x _
    exact KGraph.mem_toPalette
  simp only [Dense, KGraph.TestDense, count, Fintype.card_fin]
  rfl

private theorem testDensity_eq {k : ℕ} {I : Type} {v : I → ℕ} (F : Family k v) (S : Tests k) :
    testDensity F S = TestDensity.density F S := by
  simp only [testDensity, TestDensity.density, TestDensity.admissible, TestDensity.realizable,
    avoids_iff, dense_iff]

private theorem codegreeDensity_eq {k : ℕ} {I : Type} {v : I → ℕ} (F : Family k v) :
    codegreeDensity F = GeneralCodegreeDensity.density F := by
  simp only [codegreeDensity, GeneralCodegreeDensity.density, GeneralCodegreeDensity.admissible,
    GeneralCodegreeDensity.realizable, avoids_iff, KGraph.HasMinCodegree, KGraph.codegree,
    KGraph.neighbors]

private theorem polynomial_eq (q k : ℕ) (a : ℝ) : polynomial q k a = phi q k a := rfl
private theorem rational_eq (q : ℕ) (a : ℝ) : rational q a = psi q a := rfl

/-- An executable sufficient integer threshold, depending only on rank and input orders. -/
def bound (k : ℕ) {l : ℕ} (v : Fin l → ℕ) : ℕ :=
  max (OrdinaryTransfer.computedThreshold k (fun i => Fin (v i)))
    (max (UniformPaletteTransfer.computedThreshold k (fun i => Fin (v i)))
      (max (manuscriptRationalSingletonBound k v) (ThreeTestTransfer.threshold v)))

/-- The finite output for ordinary density. -/
def ordinaryGraph {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    Output k := by
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let G := OrdinaryTransfer.effectiveGraph F hF hk q ((le_max_left _ _).trans hq)
  exact ⟨_, G.relabel Encodable.fintypeEquivFin⟩

/-- The finite output for the complete (k−2)-layer. -/
def uniformGraph {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    Output k := by
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  exact ⟨_, UniformPaletteTransfer.effectiveGraph F hF hk q
    ((le_max_left _ _).trans ((le_max_right _ _).trans hq))⟩

/-- The common finite output for all one-missing-coordinate tests and minimum codegree. -/
def rationalGraph {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    Output k :=
  rationalSingletonAlgorithm hk hl v F hF
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))

/-- The finite rank-three output for vertex–pair density. -/
def vertexPairGraph {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) : Output 3 :=
  ThreeTestTransfer.algorithm vertexPair hl v F hF
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))

/-- The finite rank-three output for cherry density. -/
def cherryGraph {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) : Output 3 :=
  ThreeTestTransfer.algorithm cherry hl v F hF
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))

/-- Theorem 1.1, ordinary density. -/
theorem ordinary_transfer {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    let H := ordinaryGraph hk hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) ∅ = polynomial q k (testDensity F ∅) := by
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hq' : OrdinaryTransfer.computedThreshold k (fun i => Fin (v i)) ≤ q :=
    (le_max_left _ _).trans hq
  let G := OrdinaryTransfer.effectiveGraph F hF hk q hq'
  have he : G.edges.Nonempty := OrdinaryTransfer.effectiveGraph_edges_nonempty F hF hk q hq'
  refine ⟨he.image _, ?_⟩
  rw [testDensity_eq, testDensity_eq, polynomial_eq]
  change TestDensity.density (fun _ : Unit => G.relabel Encodable.fintypeEquivFin) ∅ = _
  rw [TestDensity.density_relabel_source_eq (fun _ : Unit => G)
    (fun _ => Encodable.fintypeEquivFin), TestDensity.density_empty_eq_ordinary (fun _ => he),
    TestDensity.density_empty_eq_ordinary hF]
  exact OrdinaryTransfer.density_effectiveGraph_eq F hF hk q hq'

/-- Theorem 1.1, complete-layer uniform density. -/
theorem uniform_transfer {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    let H := uniformGraph hk hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) (layer k) =
      polynomial q k (testDensity F (layer k)) := by
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hq' : UniformPaletteTransfer.computedThreshold k (fun i => Fin (v i)) ≤ q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  have h := UniformPaletteTransfer.effective_uniform_transfer F hF hk q hq'
  refine ⟨h.1, ?_⟩
  rw [testDensity_eq, testDensity_eq, polynomial_eq]
  exact h.2.1

/-- Theorem 1.1, vertex–pair density of three-graphs. -/
theorem vertex_pair_transfer {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) :
    let H := vertexPairGraph hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) vertexPair =
      polynomial q 3 (testDensity F vertexPair) := by
  have h := ThreeTestTransfer.algorithm_spec vertexPair hl v F hF
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
  have hc : TestSystem.classifyThree vertexPair = .vertexPair := by decide
  refine ⟨h.1, ?_⟩
  simpa only [vertexPairGraph, testDensity_eq, polynomial_eq, ThreeTestTransfer.tableTransform,
    hc, ThreeTestTransfer.transform] using h.2

/-- Theorem 1.2, one output simultaneously realizes every specified test density
and the minimum codegree density, at every rank at least three. -/
theorem rational_transfer {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    let H := rationalGraph hk hl v F hF q hq
    H.2.edges.Nonempty ∧
      (∀ S : Tests k, (S.biUnion id).card = k - 1 →
        testDensity (fun _ : Unit => H.2) S = rational q (testDensity F S)) ∧
      codegreeDensity (fun _ : Unit => H.2) = rational q (codegreeDensity F) := by
  have h := rationalSingletonAlgorithm_spec hk hl v F hF
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
  refine ⟨h.1, fun S hS => ?_, ?_⟩
  · simpa only [rationalGraph, testDensity_eq, rational_eq] using h.2.2.1 S hS
  · simpa only [rationalGraph, codegreeDensity_eq, rational_eq] using h.2.2.2

/-- Theorem 1.2, cherry density of three-graphs. -/
theorem cherry_transfer {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) :
    let H := cherryGraph hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) cherry =
      rational q (testDensity F cherry) := by
  have h := ThreeTestTransfer.algorithm_spec cherry hl v F hF
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
  have hc : TestSystem.classifyThree cherry = .cherry := by decide
  refine ⟨h.1, ?_⟩
  simpa only [cherryGraph, testDensity_eq, rational_eq, ThreeTestTransfer.tableTransform,
    hc, ThreeTestTransfer.transform] using h.2

end Registry
end SingletonTransfer
