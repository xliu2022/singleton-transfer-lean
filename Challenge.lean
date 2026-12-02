module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Real.Sqrt

/-!
# From forbidden families to single forbidden hypergraphs

Theorems 1.1 and 1.2 of Heng Li and Xizhi Liu. A finite, nonempty list of
nonempty uniform hypergraphs and a sufficiently large integer determine an
actual finite hypergraph. Its Turán density recovers the density of the list
through an explicit transformation. The rational construction uses the same
output for all tests missing one coordinate and for minimum codegree.

The finite algorithms below receive the forbidden graphs and numerical data
alone. Their values are supplied by the Solution. All mathematical predicates,
densities and transformation formulas used in their specifications are defined here.
-/

@[expose] public section

namespace SingletonTransfer

/-- A simple k-uniform hypergraph on V, including any isolated vertices. -/
structure KGraph (k : ℕ) (V : Type u) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = k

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

/-- An executable sufficient integer threshold, depending only on rank and input orders. -/
def bound (k : ℕ) {l : ℕ} (v : Fin l → ℕ) : ℕ := by sorry

/-- The finite output for ordinary density. -/
def ordinaryGraph {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    Output k := by sorry

/-- The finite output for the complete (k−2)-layer. -/
def uniformGraph {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    Output k := by sorry

/-- The common finite output for all one-missing-coordinate tests and minimum codegree. -/
def rationalGraph {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    Output k := by sorry

/-- The finite rank-three output for vertex–pair density. -/
def vertexPairGraph {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) : Output 3 := by sorry

/-- The finite rank-three output for cherry density. -/
def cherryGraph {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) : Output 3 := by sorry

/-- Theorem 1.1, ordinary density. -/
theorem ordinary_transfer {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    let H := ordinaryGraph hk hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) ∅ = polynomial q k (testDensity F ∅) := by
  sorry

/-- Theorem 1.1, complete-layer uniform density. -/
theorem uniform_transfer {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    let H := uniformGraph hk hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) (layer k) =
      polynomial q k (testDensity F (layer k)) := by
  sorry

/-- Theorem 1.1, vertex–pair density of three-graphs. -/
theorem vertex_pair_transfer {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) :
    let H := vertexPairGraph hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) vertexPair =
      polynomial q 3 (testDensity F vertexPair) := by
  sorry

/-- Theorem 1.2, one output simultaneously realizes every specified test density
and the minimum codegree density, at every rank at least three. -/
theorem rational_transfer {k l : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (v : Fin l → ℕ)
    (F : Family k v) (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound k v ≤ q) :
    let H := rationalGraph hk hl v F hF q hq
    H.2.edges.Nonempty ∧
      (∀ S : Tests k, (S.biUnion id).card = k - 1 →
        testDensity (fun _ : Unit => H.2) S = rational q (testDensity F S)) ∧
      codegreeDensity (fun _ : Unit => H.2) = rational q (codegreeDensity F) := by
  sorry

/-- Theorem 1.2, cherry density of three-graphs. -/
theorem cherry_transfer {l : ℕ} (hl : 0 < l) (v : Fin l → ℕ) (F : Family 3 v)
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : bound 3 v ≤ q) :
    let H := cherryGraph hl v F hF q hq
    H.2.edges.Nonempty ∧ testDensity (fun _ : Unit => H.2) cherry =
      rational q (testDensity F cherry) := by
  sorry

end Registry
end SingletonTransfer
