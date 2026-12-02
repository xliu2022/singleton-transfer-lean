module

public import SingletonTransfer.Hypergraph.Codegree
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Push

/-!
# The asymptotic codegree threshold

This module defines the supremum of the normalized codegrees attained by
arbitrarily large forbidden-free finite three-graphs. The vertex labels `Fin n`
make this a supremum over a fixed universe; relabelling proves the equivalent
formulation for every finite vertex type.

This is the limsup threshold. Its equivalence with a limit of the finite
extremal codegrees requires a sampling theorem and is not asserted here.
-/

@[expose] public section

namespace SingletonTransfer.CodegreeDensity

open ThreeGraph

universe u v
variable {V : Type u} [DecidableEq V]

/-- Arbitrarily large `F`-free hosts attain normalized minimum codegree `d`. -/
def realizable (F : ThreeGraph V) (d : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : ThreeGraph (Fin n),
    G.Free F ∧ G.HasMinCodegree (d * n)

def admissible (F : ThreeGraph V) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ realizable F d

noncomputable def density (F : ThreeGraph V) : ℝ := sSup {d | admissible F d}

theorem realizable_mono {F : ThreeGraph V} {a b : ℝ}
    (ha : realizable F a) (hba : b ≤ a) : realizable F b := by
  intro N
  obtain ⟨n, hn, G, hfree, hdegree⟩ := ha N
  exact ⟨n, hn, G, hfree,
    hdegree.mono (mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg n))⟩

theorem admissible_mono {F : ThreeGraph V} {a b : ℝ}
    (ha : admissible F a) (hb : 0 ≤ b) (hba : b ≤ a) : admissible F b :=
  ⟨hb, hba.trans ha.2.1, realizable_mono ha.2.2 hba⟩

theorem empty_free {F : ThreeGraph V} (hF : F.edges.Nonempty)
    (W : Type*) [DecidableEq W] : (ThreeGraph.empty W).Free F := by
  rintro ⟨f⟩
  obtain ⟨e, he⟩ := hF
  obtain ⟨x, y, z, _, hxyz⟩ := ThreeGraph.mem_edges_iff.mp he
  exact ThreeGraph.not_edge_empty _ _ _ (f.map_edge hxyz)

theorem realizable_zero {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    realizable F 0 := by
  intro N
  refine ⟨N, le_rfl, ThreeGraph.empty (Fin N), empty_free hF _, ?_⟩
  simpa using ThreeGraph.hasMinCodegree_zero (ThreeGraph.empty (Fin N))

theorem admissible_zero {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    admissible F 0 := ⟨le_rfl, zero_le_one, realizable_zero hF⟩

theorem admissible_bddAbove (F : ThreeGraph V) : BddAbove {d | admissible F d} :=
  ⟨1, fun _ ha => ha.2.1⟩

theorem admissible_nonempty {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    {d | admissible F d}.Nonempty := ⟨0, admissible_zero hF⟩

theorem le_density {F : ThreeGraph V} {d : ℝ} (hd : admissible F d) :
    d ≤ density F := le_csSup (admissible_bddAbove F) hd

theorem density_nonneg {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    0 ≤ density F := le_density (admissible_zero hF)

theorem density_le_one {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    density F ≤ 1 := csSup_le (admissible_nonempty hF) (fun _ ha => ha.2.1)

theorem density_le {F : ThreeGraph V} (hF : F.edges.Nonempty) {d : ℝ}
    (h : ∀ a, admissible F a → a ≤ d) : density F ≤ d :=
  csSup_le (admissible_nonempty hF) h

theorem exists_admissible_gt {F : ThreeGraph V} (hF : F.edges.Nonempty) {d : ℝ}
    (hd : d < density F) : ∃ a, admissible F a ∧ d < a :=
  (lt_csSup_iff (admissible_bddAbove F) (admissible_nonempty hF)).mp hd

theorem realizable_of_lt_density {F : ThreeGraph V} (hF : F.edges.Nonempty)
    {d : ℝ} (hd : d < density F) : realizable F d := by
  obtain ⟨a, ha, hda⟩ := exists_admissible_gt hF hd
  exact realizable_mono ha.2.2 hda.le

/-- A strict threshold surplus forces a copy in every sufficiently large host. -/
theorem eventually_embeds {F : ThreeGraph V} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : density F < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : ThreeGraph (Fin n),
      G.HasMinCodegree (d * n) → Nonempty (Embedding F G) := by
  have hnot : ¬ realizable F d := by
    intro hd
    exact (not_le_of_gt h) (le_density ⟨hd0, hd1, hd⟩)
  classical
  unfold realizable at hnot
  push Not at hnot
  obtain ⟨N, hN⟩ := hnot
  refine ⟨N, fun n hn G hG => ?_⟩
  by_contra hemb
  exact hN n hn G hemb hG

/-- The cutoff is independent of the representation of the finite vertex set. -/
theorem eventually_embeds_finite {F : ThreeGraph V} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : density F < d) :
    ∃ N : ℕ, ∀ (W : Type v) [DecidableEq W] [Fintype W] (G : ThreeGraph W),
      N ≤ Fintype.card W → G.HasMinCodegree (d * Fintype.card W) →
      Nonempty (Embedding F G) := by
  obtain ⟨N, hN⟩ := eventually_embeds hd0 hd1 h
  refine ⟨N, ?_⟩
  intro W _ _ G hcard hG
  let e := Fintype.equivFin W
  have hrel : (G.relabel e).HasMinCodegree (d * Fintype.card W) :=
    (ThreeGraph.hasMinCodegree_relabel G e _).mpr hG
  obtain ⟨f⟩ := hN (Fintype.card W) hcard (G.relabel e) hrel
  exact ⟨(G.relabelInverseEmbedding e).comp f⟩

/-- A uniform forcing bound is an upper bound on the threshold. -/
theorem density_le_of_eventually_embeds {F : ThreeGraph V}
    (hF : F.edges.Nonempty) {d : ℝ}
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : ThreeGraph (Fin n),
      G.HasMinCodegree (d * n) → Nonempty (Embedding F G)) : density F ≤ d := by
  apply density_le hF
  intro a ha
  by_contra hda
  have hda' : d ≤ a := (lt_of_not_ge hda).le
  obtain ⟨N, hN⟩ := h
  obtain ⟨n, hn, G, hfree, hG⟩ := ha.2.2 N
  exact hfree (hN n hn G
    (hG.mono (mul_le_mul_of_nonneg_right hda' (Nat.cast_nonneg n))))

end SingletonTransfer.CodegreeDensity
