module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Transferring Turán densities and extremal structures to single forbidden hypergraphs

Theorem 1.1 of Heng Li and Xizhi Liu transfers the entire extremal limit space,
near-extremal finite graphs in both directions, and the ordinary stability number
to the same single forbidden graph. Corollary 1.2 realizes every positive finite
stability number and infinity with a single forbidden triple system.

A graph of rank `r + 3` has arbitrary uniformity at least three. Families indexed
by `Fin (l + 1)` are finite and nonempty. In a join, the data part has mass `b`
and each of the `q` root classes has mass `w`.
-/

@[expose] public section

namespace SingletonTransfer

/-- A simple uniform hypergraph with its full vertex set, including isolates. -/
structure KGraph (k : ℕ) (V : Type u) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = k

namespace StructureRegistry

open Filter
open scoped Topology BigOperators symmDiff

/-- A finite labelled hypergraph and its order. -/
abbrev Graph (k : ℕ) := Σ n : ℕ, KGraph k (Fin n)

/-- A computable sufficient threshold as a function of rank and largest input order. -/
def threshold (k m : ℕ) : ℕ := by sorry

noncomputable section
attribute [local instance] Classical.propDecidable

def mapsEdges {k : ℕ} {V W : Type*} [DecidableEq W] (A : KGraph k V)
    (G : KGraph k W) (f : V → W) : Prop := ∀ e ∈ A.edges, e.image f ∈ G.edges

/-- Forbidden copies use injections. The data cleanup also excludes arbitrary homomorphisms. -/
def avoids {k : ℕ} {I V : Type*} [DecidableEq V] (F : I → Graph k) (G : KGraph k V) : Prop :=
  ∀ i, ¬ ∃ f : Fin (F i).1 ↪ V, mapsEdges (F i).2 G f

def homFree {k : ℕ} {I V : Type*} [DecidableEq V] (F : I → Graph k) (G : KGraph k V) : Prop :=
  ∀ i, ¬ ∃ f : Fin (F i).1 → V, mapsEdges (F i).2 G f

/-- Supremal edge density attained in arbitrarily large forbidden-free graphs. -/
def density {k : ℕ} {I : Type*} (F : I → Graph k) : ℝ :=
  sSup {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n),
    avoids F G ∧ d ≤ (G.edges.card : ℝ) / n.choose k}

def edgeWeight {k : ℕ} {V : Type*} [Fintype V] (G : KGraph k V) : ℝ :=
  (k.factorial : ℝ) * G.edges.card / (Fintype.card V : ℝ) ^ k

def near {k : ℕ} {I : Type*} (F : I → Graph k) (n : ℕ → ℕ)
    (G : (j : ℕ) → KGraph k (Fin (n j))) : Prop :=
  Tendsto n atTop atTop ∧ (∀ j, avoids F (G j)) ∧
    Tendsto (fun j => edgeWeight (G j)) atTop (𝓝 (density F))

def rename {k : ℕ} {V W : Type*} [DecidableEq W] (G : KGraph k V) (e : V ≃ W) :
    KGraph k W where
  edges := G.edges.image (fun s => s.image e)
  uniform := by
    rintro _ ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_image_of_injective s e.injective]
    exact G.uniform s hs

/-- Normalized symmetric difference minimized over every vertex permutation. -/
def edit {k n : ℕ} (G H : KGraph k (Fin n)) : ℝ :=
  (k.factorial : ℝ) / (n : ℝ)^k * @Nat.find
    (fun m => ∃ e : Equiv.Perm (Fin n), (G.edges ∆ (rename H e).edges).card = m)
    (fun _ => Classical.propDecidable _) ⟨_, Equiv.refl _, rfl⟩

def stableWith {k : ℕ} {I : Type*} (F : I → Graph k) (t : ℕ) : Prop :=
  0 < t ∧ ∃ T : (n : ℕ) → Fin t → KGraph k (Fin n),
    ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))), near F n G →
      Tendsto (fun j => if ht : 0 < t then
        Finset.univ.inf' (show (Finset.univ : Finset (Fin t)).Nonempty from
          ⟨⟨0, ht⟩, Finset.mem_univ _⟩) (fun i => edit (G j) (T (n j) i)) else 0)
        atTop (𝓝 0)

/-- The least size of a comparison family chosen at every order, or infinity. -/
def stability {k : ℕ} {I : Type*} (F : I → Graph k) : ℕ∞ :=
  if h : ∃ t, stableWith F t then (Nat.find h : ℕ∞) else ⊤

def objective (q k : ℕ) (a s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (q.descFactorial j : ℝ) / (q : ℝ)^j *
    s^j * (1-s)^(k-j)) - (1-a) * (1-s)^k

def transform (q k : ℕ) (a : ℝ) : ℝ := sSup (objective q k a '' Set.Icc 0 1)

abbrev Profile (k : ℕ) := Graph k → Set.Icc (0 : ℝ) 1

def homDensity {k n : ℕ} (A : Graph k) (G : KGraph k (Fin n)) : ℝ :=
  (((Finset.univ.filter (mapsEdges A.2 G)).card : ℕ) : ℝ) / (n : ℝ)^A.1

theorem edgeTest_uniform (k : ℕ) (e : Finset (Fin k))
    (he : e ∈ ({Finset.univ} : Finset (Finset (Fin k)))) : e.card = k :=
  (congrArg Finset.card (Finset.mem_singleton.mp he)).trans
    (Finset.card_univ.trans (Fintype.card_fin k))

def edgeTest (k : ℕ) : Graph k := ⟨k, ⟨{Finset.univ}, edgeTest_uniform k⟩⟩

/-- The product-topology closure of finite homomorphism profiles, restricted to
vanishing forbidden coordinates and maximum edge density. -/
def extremal {k : ℕ} {I : Type*} (F : I → Graph k) : Set (Profile k) :=
  {p | p ∈ closure {v | ∃ n : ℕ, 0 < n ∧ ∃ G : KGraph k (Fin n),
          ∀ A, (v A : ℝ) = homDensity A G} ∧
    (∀ i, (p (F i) : ℝ) = 0) ∧ (p (edgeTest k) : ℝ) = density F}

/-- The induced test on a set of data vertices in standard finite labels. -/
def induced {k : ℕ} (A : Graph k) (S : Finset (Fin A.1)) : Graph k :=
  if S = Finset.univ then A else
    let B : KGraph k S :=
      ⟨Finset.univ.filter (fun e : Finset S => e.card = k ∧ e.image Subtype.val ∈ A.2.edges),
       fun _ he => (Finset.mem_filter.mp he).2.1⟩
    ⟨S.card, rename B (Finset.equivFinOfCardEq rfl)⟩

/-- Each source vertex chooses data or one root independently. A repeated root
on any source edge contributes zero. The remaining data vertices induce a test. -/
def joinCoordinate {k : ℕ} (q : ℕ) (b w : ℝ) (p : Profile k) (A : Graph k) : ℝ :=
  ∑ l : Fin A.1 → Option (Fin q),
    if ∀ t : Fin k → Fin A.1, Finset.univ.image t ∈ A.2.edges →
        ∀ i j a, l (t i) = some a → l (t j) = some a → i = j then
      (∏ v, (l v).elim b (fun _ => w)) *
        (p (induced A (Finset.univ.filter (fun v => l v = none))) : ℝ)
    else 0

def cross {V I : Type*} (l : V → Option I) (e : Finset V) : Prop :=
  (∃ x ∈ e, l x ≠ none) ∧ ∀ x ∈ e, ∀ y ∈ e, l x = l y → l x ≠ none → x = y

def fiber {q n : ℕ} (l : Fin n → Option (Fin q)) (i : Option (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => l x = i)

/-- On the original vertices, retain the data edges and add exactly the
crossing rank-k edges that use each root class at most once. -/
def joinEdges {k q n : ℕ} (l : Fin n → Option (Fin q)) (B : KGraph k (fiber l none)) :=
  B.edges.image (fun e => e.image Subtype.val) ∪ (Finset.univ.powersetCard k).filter (cross l)

def recovery {k q : ℕ} {I : Type*} (F : I → Graph k) (H : Graph k) (b w : ℝ) : Prop :=
  ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))), near (fun _ : Unit => H) n G →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ l : Fin (n j) → Option (Fin q), ∃ B : KGraph k (fiber l none),
        homFree F B ∧ (∀ e ∈ B.edges, e.image Subtype.val ∈ (G j).edges) ∧
        (∀ i : Fin q, |((fiber l (some i)).card : ℝ) - w * (n j)| ≤ ε * (n j)) ∧
        |((fiber l none).card : ℝ) - b * (n j)| ≤ ε * (n j) ∧
        (∃ J : KGraph k (Fin (n j)), J.edges = joinEdges l B ∧
          homFree (fun _ : Unit => H) J ∧ (((G j).edges ∆ J.edges).card : ℝ) ≤ ε * (n j : ℝ)^k) ∧
        density F - ε ≤ edgeWeight B

abbrev JoinVertices (q m n : ℕ) := Fin n ⊕ (Σ _ : Fin q, Fin m)

def rootLabel {q m n : ℕ} : JoinVertices q m n → Option (Fin q)
  | Sum.inl _ => none
  | Sum.inr x => some x.1

def rootSize (w b : ℝ) (n : ℕ) : ℕ := ⌊(w/b) * n⌋₊

/-- Round every root class down to the same size, then put the join in finite labels. -/
def rounded {k n : ℕ} (q : ℕ) (w b : ℝ) (B : KGraph k (Fin n)) :
    KGraph k (Fin (n + q * rootSize w b n)) := by
  let V := JoinVertices q (rootSize w b n) n
  let edges : Finset (Finset V) := B.edges.image (fun e => e.image Sum.inl) ∪
    (Finset.univ.powersetCard k).filter (cross rootLabel)
  let J : KGraph k V := ⟨edges, by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact B.uniform _ ha
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2⟩
  exact rename J (Fintype.equivFinOfCardEq (by simp [V, JoinVertices]))

def lifting {k q : ℕ} {I : Type*} (F : I → Graph k) (H : Graph k) (b w : ℝ) : Prop :=
  ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))), near F n G →
    ∃ B : (j : ℕ) → KGraph k (Fin (n j)),
      (∀ j, (B j).edges ⊆ (G j).edges ∧ homFree F (B j)) ∧
      Tendsto (fun j => (((G j).edges \ (B j).edges).card : ℝ) / (n j : ℝ)^k) atTop (𝓝 0) ∧
      near F n B ∧ near (fun _ : Unit => H) (fun j => n j + q * rootSize w b (n j))
        (fun j => rounded q w b (B j)) ∧
      ∀ j, |((n j + q * rootSize w b (n j) : ℕ) : ℝ) - (n j : ℝ)/b| ≤ q

def maxOrder {k l : ℕ} (F : Fin (l+1) → Graph k) : ℕ := Finset.univ.sup (fun i => (F i).1)

/-- The single forbidden graph, on a finite ordinal, from the manuscript construction. -/
noncomputable def target {r l : ℕ} (F : Fin (l+1) → Graph (r+3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (q : ℕ) (hq : threshold (r+3) (maxOrder F) ≤ q) : Graph (r+3) := by sorry

/-- Theorem 1.1. All clauses use the same forbidden graph and optimizing masses. -/
theorem structural_transfer {r l : ℕ} (F : Fin (l+1) → Graph (r+3))
    (hF : ∀ i, (F i).2.edges.Nonempty) (q : ℕ) (hq : threshold (r+3) (maxOrder F) ≤ q) :
    let H := target F hF q hq
    let single := fun _ : Unit => H
    H.2.edges.Nonempty ∧ density single = transform q (r+3) (density F) ∧
      ∃ b w : ℝ, 0 < b ∧ 0 < w ∧ b + q*w = 1 ∧
        objective q (r+3) (density F) (1-b) = transform q (r+3) (density F) ∧
        (∃ J : extremal F ≃ₜ extremal single, ∀ p A, ((J p).val A : ℝ) = joinCoordinate q b w p.val A) ∧
        recovery (q := q) F H b w ∧ lifting (q := q) F H b w ∧ stability single = stability F := by
  sorry

/-- Corollary 1.2. A finite nonempty triple system realizes each positive stability number. -/
theorem stability_spectrum (t : ℕ∞) (ht : 0 < t) :
    ∃ H : Graph 3, H.2.edges.Nonempty ∧ stability (fun _ : Unit => H) = t := by
  sorry

end
end StructureRegistry
end SingletonTransfer
