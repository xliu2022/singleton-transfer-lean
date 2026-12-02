module

public import SingletonTransfer.Hypergraph.EdgeDensity
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Coordinate test systems and their actual finite domains

A relation is specified on each tested set of coordinate positions. The
domain contains every ordered tuple satisfying those relations, including
tuples with repeated entries. The edge count uses the graph's actual ordered
edge relation, which contains only injective tuples.
-/

@[expose] public section

namespace SingletonTransfer

/-- A finite collection of tested coordinate sets. -/
abbrev TestSystem (k : ℕ) := Finset (Finset (Fin k))

namespace TestSystem

open scoped BigOperators

universe u
variable {k : ℕ} {V : Type u}

/-- A finite relation on the assignments to each tested coordinate set. -/
abbrev Relations (S : TestSystem k) (V : Type u) :=
  ∀ U : S, Finset (U.val → V)

section Finite

variable [Fintype V] [DecidableEq V]

/-- The complete set of ordered tuples passing all the specified tests. -/
def domain (S : TestSystem k) (Q : Relations S V) : Finset (Fin k → V) :=
  Finset.univ.filter fun x => ∀ U : S, (fun i : U.val => x i.val) ∈ Q U

@[simp] theorem mem_domain {S : TestSystem k} {Q : Relations S V}
    {x : Fin k → V} :
    x ∈ domain S Q ↔ ∀ U : S, (fun i : U.val => x i.val) ∈ Q U := by
  simp [domain]

/-- Ordered edge tuples in the actual test domain. -/
def edgeCount (G : KGraph k V) (S : TestSystem k) (Q : Relations S V) : ℕ :=
  ((domain S Q).filter fun x => x ∈ G.toPalette.tuples).card

theorem edgeCount_le_domain_card (G : KGraph k V) (S : TestSystem k)
    (Q : Relations S V) : edgeCount G S Q ≤ (domain S Q).card :=
  Finset.card_filter_le _ _

theorem domain_card_le (S : TestSystem k) (Q : Relations S V) :
    (domain S Q).card ≤ Fintype.card V ^ k := by
  calc
    (domain S Q).card ≤ Fintype.card (Fin k → V) := Finset.card_le_univ _
    _ = Fintype.card V ^ k := by simp

/-- The relation collection that imposes no restriction at any tested set. -/
def Relations.full (S : TestSystem k) : Relations S V := fun _ => Finset.univ

@[simp] theorem domain_full (S : TestSystem k) :
    domain S (Relations.full S : Relations S V) = Finset.univ := by
  ext x
  simp [domain, Relations.full]

@[simp] theorem edgeCount_full (G : KGraph k V) (S : TestSystem k) :
    edgeCount G S (Relations.full S) = G.toPalette.tuples.card := by
  simp [edgeCount, KGraph.toPalette]

@[simp] theorem edgeCount_empty_graph (S : TestSystem k) (Q : Relations S V) :
    edgeCount (KGraph.empty k V) S Q = 0 := by
  simp [edgeCount, KGraph.toPalette]

@[simp] theorem domain_empty (Q : Relations (∅ : TestSystem k) V) :
    domain ∅ Q = Finset.univ := by
  ext x
  simp [domain]

@[simp] theorem edgeCount_empty (G : KGraph k V)
    (Q : Relations (∅ : TestSystem k) V) :
    edgeCount G ∅ Q = G.toPalette.tuples.card := by
  simp [edgeCount, KGraph.toPalette]

/-- Combine every old constraint supported on a new coordinate set. -/
def Relations.lift {S : TestSystem k} (Q : Relations S V) (T : TestSystem k) :
    Relations T V := fun W => Finset.univ.filter fun y =>
      ∀ U : S, ∀ h : U.val ⊆ W.val,
        (fun i : U.val => y ⟨i.val, h i.property⟩) ∈ Q U

/-- Larger coordinate tests can express every smaller supported test. -/
theorem domain_lift {S T : TestSystem k} (Q : Relations S V)
    (hST : ∀ U ∈ S, ∃ W ∈ T, U ⊆ W) :
    domain T (Q.lift T) = domain S Q := by
  ext x
  simp only [mem_domain, Relations.lift, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx U
    obtain ⟨W, hW, hUW⟩ := hST U.val U.property
    exact hx ⟨W, hW⟩ U hUW
  · intro hx W U hUW
    exact hx U

theorem edgeCount_lift (G : KGraph k V) {S T : TestSystem k}
    (Q : Relations S V) (hST : ∀ U ∈ S, ∃ W ∈ T, U ⊆ W) :
    edgeCount G T (Q.lift T) = edgeCount G S Q := by
  rw [edgeCount, domain_lift Q hST]
  rfl

omit [DecidableEq V] in
/-- The number of possible relation collections, with their true coordinate sizes. -/
theorem card_relations (S : TestSystem k) :
    Fintype.card (Relations S V) = 2 ^ (∑ U : S, Fintype.card V ^ U.val.card) := by
  simp [Relations, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

end Finite

/-- Every coordinate set of a specified size. -/
def layer (k r : ℕ) : TestSystem k := Finset.univ.powersetCard r

@[simp] theorem mem_layer {r : ℕ} {U : Finset (Fin k)} :
    U ∈ layer k r ↔ U.card = r := by
  simp [layer]

@[simp] theorem card_layer (k r : ℕ) : (layer k r).card = k.choose r := by
  simp [layer]

/-- The complete `(k-2)`-uniform coordinate layer from the manuscript. -/
def completeLayer (k : ℕ) : TestSystem k := layer k (k - 2)

@[simp] theorem mem_completeLayer {U : Finset (Fin k)} :
    U ∈ completeLayer k ↔ U.card = k - 2 := mem_layer

theorem card_relations_layer [Fintype V] [DecidableEq V] (k r : ℕ) :
    Fintype.card (Relations (layer k r) V) =
      2 ^ (k.choose r * Fintype.card V ^ r) := by
  rw [card_relations]
  have hcard (U : layer k r) : U.val.card = r := mem_layer.mp U.property
  simp_rw [hcard]
  simp

theorem card_relations_completeLayer [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (Relations (completeLayer k) V) =
      2 ^ (k.choose (k - 2) * Fintype.card V ^ (k - 2)) :=
  card_relations_layer k (k - 2)

end TestSystem
end SingletonTransfer
