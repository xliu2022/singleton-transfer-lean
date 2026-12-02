module

public import SingletonTransfer.Hypergraph.CliqueTests
public import SingletonTransfer.Regularity.Relative

/-!
# Relative regularity on unions of lower-graph cliques

A test consists of `q` actual subgraphs of a fixed lower graph `L` and the
union of their `k`-cliques. Relative regularity compares the density of `G`
on every large such union with a prescribed density. The general finite
regularity/discrepancy estimates apply directly to these tests.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Regularity

universe u

variable {k r q : ℕ} {V : Type u}

/-- Adding edges to the lower graph preserves every clique. -/
theorem IsClique.mono_graph {L L' : KGraph r V} {e : Finset V}
    (h : L.IsClique e) (hLL' : L.edges ⊆ L'.edges) : L'.IsClique e :=
  fun s hs hcard => hLL' (h s hs hcard)

variable [Fintype V] [DecidableEq V]

theorem cliqueGraph_mono {L L' : KGraph r V}
    (hLL' : L.edges ⊆ L'.edges) (k : ℕ) :
    (L.cliqueGraph k).edges ⊆ (L'.cliqueGraph k).edges := by
  intro e he
  obtain ⟨hcard, hclique⟩ := mem_cliqueGraph.mp he
  exact mem_cliqueGraph.mpr ⟨hcard, hclique.mono_graph hLL'⟩

/-- The union of the `k`-cliques of an actual `q`-tuple of lower graphs. -/
def cliqueUnion (Q : Fin q → KGraph r V) (k : ℕ) : Finset (Finset V) :=
  Finset.univ.biUnion fun j => (Q j).cliqueGraph k |>.edges

@[simp] theorem mem_cliqueUnion {Q : Fin q → KGraph r V} {e : Finset V} :
    e ∈ cliqueUnion Q k ↔ ∃ j, e ∈ ((Q j).cliqueGraph k).edges := by
  simp [cliqueUnion]

theorem cliqueUnion_subset (L : KGraph r V) (Q : Fin q → KGraph r V)
    (hQ : ∀ j, (Q j).edges ⊆ L.edges) :
    cliqueUnion Q k ⊆ (L.cliqueGraph k).edges := by
  intro e he
  obtain ⟨j, hj⟩ := mem_cliqueUnion.mp he
  exact cliqueGraph_mono (hQ j) k hj

@[simp] theorem cliqueUnion_zero (Q : Fin 0 → KGraph r V) (k : ℕ) :
    cliqueUnion Q k = ∅ := by
  simp [cliqueUnion]

@[simp] theorem cliqueUnion_one (Q : Fin 1 → KGraph r V) (k : ℕ) :
    cliqueUnion Q k = ((Q 0).cliqueGraph k).edges := by
  ext e
  rw [mem_cliqueUnion]
  constructor
  · rintro ⟨j, hj⟩
    simpa only [Fin.eq_zero j] using hj
  · exact fun he => ⟨0, he⟩

theorem cliqueUnion_const (L : KGraph r V) (k : ℕ) (hq : 0 < q) :
    cliqueUnion (fun _ : Fin q => L) k = (L.cliqueGraph k).edges := by
  ext e
  rw [mem_cliqueUnion]
  exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨⟨0, hq⟩, he⟩⟩

/-- A permitted test is a union of cliques of `q` subgraphs of `L`. -/
def IsCliqueUnion (L : KGraph r V) (k q : ℕ) (B : Finset (Finset V)) : Prop :=
  ∃ Q : Fin q → KGraph r V,
    (∀ j, (Q j).edges ⊆ L.edges) ∧ cliqueUnion Q k = B

theorem IsCliqueUnion.subset {L : KGraph r V} {B : Finset (Finset V)}
    (hB : L.IsCliqueUnion k q B) : B ⊆ (L.cliqueGraph k).edges := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  exact cliqueUnion_subset L Q hQ

theorem isCliqueUnion_ambient (L : KGraph r V) (k : ℕ) (hq : 0 < q) :
    L.IsCliqueUnion k q (L.cliqueGraph k).edges :=
  ⟨fun _ => L, fun _ => Finset.Subset.refl _, cliqueUnion_const L k hq⟩

/-- Relative density in the lower clique graph is the actual ratio of
edge/clique intersection size to clique size, including zero denominators. -/
theorem relativeDensity_cliqueGraph (G : KGraph k V) (L : KGraph r V) :
    relativeDensity G.edges (L.cliqueGraph k).edges =
      ((G.cliqueRestriction L).edges.card : ℝ) /
        ((L.cliqueGraph k).edges.card : ℝ) := by
  rw [relativeDensity, ← cliqueRestriction_edges]

/-- Relative regularity on the unions of cliques of `q` lower subgraphs. -/
def CliqueRegular (G : KGraph k V) (L : KGraph r V) (q : ℕ) (d δ : ℝ) : Prop :=
  RegularOn G.edges (L.cliqueGraph k).edges (L.IsCliqueUnion k q) d δ

/-- The corresponding unnormalized discrepancy bound on every clique union. -/
def CliqueDiscrepancy (G : KGraph k V) (L : KGraph r V) (q : ℕ)
    (d θ : ℝ) : Prop :=
  DiscrepancyOn G.edges (L.cliqueGraph k).edges (L.IsCliqueUnion k q) d θ

theorem cliqueRegular_iff (G : KGraph k V) (L : KGraph r V) (q : ℕ) (d δ : ℝ) :
    G.CliqueRegular L q d δ ↔
      ∀ Q : Fin q → KGraph r V, (∀ j, (Q j).edges ⊆ L.edges) →
        δ * ((L.cliqueGraph k).edges.card : ℝ) ≤ (cliqueUnion Q k).card →
          |relativeDensity G.edges (cliqueUnion Q k) - d| ≤ δ := by
  constructor
  · intro h Q hQ hlarge
    exact h _ ⟨Q, hQ, rfl⟩ (cliqueUnion_subset L Q hQ) hlarge
  · intro h B hB _ hlarge
    obtain ⟨Q, hQ, rfl⟩ := hB
    exact h Q hQ hlarge

theorem cliqueDiscrepancy_iff (G : KGraph k V) (L : KGraph r V) (q : ℕ)
    (d θ : ℝ) :
    G.CliqueDiscrepancy L q d θ ↔
      ∀ Q : Fin q → KGraph r V, (∀ j, (Q j).edges ⊆ L.edges) →
        |discrepancy G.edges (cliqueUnion Q k) d| ≤
          θ * ((L.cliqueGraph k).edges.card : ℝ) := by
  constructor
  · intro h Q hQ
    exact h _ ⟨Q, hQ, rfl⟩ (cliqueUnion_subset L Q hQ)
  · intro h B hB _
    obtain ⟨Q, hQ, rfl⟩ := hB
    exact h Q hQ

theorem CliqueRegular.mono_error {G : KGraph k V} {L : KGraph r V}
    {d δ δ' : ℝ} (h : G.CliqueRegular L q d δ) (hδ : δ ≤ δ') :
    G.CliqueRegular L q d δ' :=
  RegularOn.mono_error h hδ

/-- Regularity with error `δ` bounds the discrepancy of every actual
clique-union test by `δ` times the ambient number of cliques. -/
theorem CliqueRegular.discrepancyOn {G : KGraph k V} {L : KGraph r V}
    {d δ : ℝ} (h : G.CliqueRegular L q d δ) (hd : d ∈ Set.Icc 0 1)
    (hδ : 0 ≤ δ) : G.CliqueDiscrepancy L q d δ :=
  RegularOn.discrepancyOn h hd hδ

/-- A `δ²` discrepancy bound gives `δ` relative regularity whenever the
ambient clique set is nonempty. -/
theorem CliqueDiscrepancy.regularOn {G : KGraph k V} {L : KGraph r V}
    {d δ : ℝ} (h : G.CliqueDiscrepancy L q d (δ ^ 2))
    (hL : (L.cliqueGraph k).edges.Nonempty) (hδ : 0 < δ) :
    G.CliqueRegular L q d δ :=
  DiscrepancyOn.regularOn h hL hδ

theorem CliqueRegular.ambient {G : KGraph k V} {L : KGraph r V}
    {d δ : ℝ} (h : G.CliqueRegular L q d δ) (hq : 0 < q) (hδ : δ ≤ 1) :
    |relativeDensity G.edges (L.cliqueGraph k).edges - d| ≤ δ :=
  RegularOn.ambient h (isCliqueUnion_ambient L k hq) hδ

/-- For one lower subgraph the tests are exactly its individual clique sets. -/
theorem cliqueRegular_one_iff (G : KGraph k V) (L : KGraph r V) (d δ : ℝ) :
    G.CliqueRegular L 1 d δ ↔
      ∀ J : KGraph r V, J.edges ⊆ L.edges →
        δ * ((L.cliqueGraph k).edges.card : ℝ) ≤ (J.cliqueGraph k).edges.card →
          |relativeDensity G.edges (J.cliqueGraph k).edges - d| ≤ δ := by
  rw [cliqueRegular_iff]
  constructor
  · intro h J hJ hlarge
    simpa only [cliqueUnion_one] using h (fun _ => J) (fun _ => hJ) (by
      simpa only [cliqueUnion_one] using hlarge)
  · intro h Q hQ hlarge
    simpa only [cliqueUnion_one] using h (Q 0) (hQ 0) (by
      simpa only [cliqueUnion_one] using hlarge)

/-- With no lower subgraphs the only test is empty. The statement records
the exact regularity condition even when the ambient clique set is empty. -/
theorem cliqueRegular_zero_iff (G : KGraph k V) (L : KGraph r V) (d δ : ℝ) :
    G.CliqueRegular L 0 d δ ↔
      (δ * ((L.cliqueGraph k).edges.card : ℝ) ≤ 0 → |d| ≤ δ) := by
  rw [cliqueRegular_iff]
  simp only [cliqueUnion_zero, Finset.card_empty, Nat.cast_zero,
    relativeDensity_empty, zero_sub, abs_neg]
  constructor
  · intro h hlarge
    exact h (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) hlarge
  · exact fun h _ _ => h

/-- Empty ambient clique sets retain the zero-density convention rather
than discarding their empty test. -/
theorem cliqueRegular_empty_iff (G : KGraph k V) (L : KGraph r V) (q : ℕ)
    (d δ : ℝ) (hL : (L.cliqueGraph k).edges = ∅) :
    G.CliqueRegular L q d δ ↔ |d| ≤ δ := by
  rw [cliqueRegular_iff]
  constructor
  · intro h
    have hQ : cliqueUnion (fun _ : Fin q => L) k = ∅ :=
      Finset.subset_empty.mp (hL ▸ cliqueUnion_subset L _ (fun _ =>
        Finset.Subset.refl _))
    have hh := h (fun _ => L) (fun _ => Finset.Subset.refl _) (by simp [hL, hQ])
    simpa only [hQ, relativeDensity_empty, zero_sub, abs_neg] using hh
  · intro h Q hQ _
    have hempty : cliqueUnion Q k = ∅ :=
      Finset.subset_empty.mp (hL ▸ cliqueUnion_subset L Q hQ)
    simpa only [hempty, relativeDensity_empty, zero_sub, abs_neg] using h

end SingletonTransfer.KGraph
