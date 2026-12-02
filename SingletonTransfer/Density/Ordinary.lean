module

public import SingletonTransfer.Hypergraph.EdgeDensity
public import SingletonTransfer.Hypergraph.Relabel
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Push

/-!
# Ordinary Turán density of a forbidden family

The hosts are actual finite simple uniform hypergraphs, with the standard
normalization by the number of possible edges. A density is realizable when
arbitrarily large hosts avoiding every injective forbidden copy attain it.
Relabelling makes the use of `Fin n` independent of vertex representation.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z

variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]

omit [DecidableEq U] in
@[simp] theorem free_relabel {G : KGraph k V} {F : KGraph k U} (e : V ≃ W) :
    (G.relabel e).Free F ↔ G.Free F := by
  constructor
  · intro h
    exact h.precomp (G.relabelEmbedding e)
  · intro h
    exact h.precomp (G.relabelInverseEmbedding e)

omit [DecidableEq U] in
@[simp] theorem homFree_relabel {G : KGraph k V} {F : KGraph k U} (e : V ≃ W) :
    (G.relabel e).HomFree F ↔ G.HomFree F := by
  constructor
  · intro h
    exact h.precomp (G.relabelEmbedding e).toHom
  · intro h
    exact h.precomp (G.relabelInverseEmbedding e).toHom

omit [DecidableEq V] in
@[simp] theorem edgeDensity_relabel [Fintype V] [Fintype W]
    (G : KGraph k V) (e : V ≃ W) : (G.relabel e).edgeDensity = G.edgeDensity := by
  simp only [edgeDensity, card_edges_relabel, Fintype.card_congr e]

omit [DecidableEq W] in
theorem Free.induce {G : KGraph k V} {F : KGraph k W}
    (hG : G.Free F) (S : Finset V) : (G.induce S).Free F :=
  hG.precomp (G.induceEmbedding S)

variable {ι : Type z} {C : ι → Type w}

@[simp] theorem freeFamily_relabel {F : ∀ i, KGraph k (C i)} {G : KGraph k V}
    (e : V ≃ W) : FreeFamily F (G.relabel e) ↔ FreeFamily F G := by
  simp only [FreeFamily, free_relabel]

@[simp] theorem homFreeFamily_relabel {F : ∀ i, KGraph k (C i)} {G : KGraph k V}
    (e : V ≃ W) : HomFreeFamily F (G.relabel e) ↔ HomFreeFamily F G := by
  simp only [HomFreeFamily, homFree_relabel]

theorem FreeFamily.induce {F : ∀ i, KGraph k (C i)} {G : KGraph k V}
    (hG : FreeFamily F G) (S : Finset V) : FreeFamily F (G.induce S) :=
  fun i => (hG i).induce S

end SingletonTransfer.KGraph

namespace SingletonTransfer.OrdinaryDensity

open KGraph

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- Arbitrarily large forbidden-free hosts attain the specified edge density. -/
def realizable (F : ∀ i, KGraph k (C i)) (d : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n),
    FreeFamily F G ∧ d ≤ G.edgeDensity

def admissible (F : ∀ i, KGraph k (C i)) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ realizable F d

/-- The ordinary Turán density of an indexed forbidden family. -/
noncomputable def density (F : ∀ i, KGraph k (C i)) : ℝ :=
  sSup {d | admissible F d}

theorem realizable_mono {F : ∀ i, KGraph k (C i)} {a b : ℝ}
    (ha : realizable F a) (hba : b ≤ a) : realizable F b := by
  intro N
  obtain ⟨n, hn, G, hfree, hG⟩ := ha N
  exact ⟨n, hn, G, hfree, hba.trans hG⟩

theorem admissible_mono {F : ∀ i, KGraph k (C i)} {a b : ℝ}
    (ha : admissible F a) (hb : 0 ≤ b) (hba : b ≤ a) : admissible F b :=
  ⟨hb, hba.trans ha.2.1, realizable_mono ha.2.2 hba⟩

theorem realizable_zero {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : realizable F 0 := by
  intro N
  exact ⟨N, le_rfl, KGraph.empty k (Fin N), empty_freeFamily F hF,
    (KGraph.empty k (Fin N)).edgeDensity_nonneg⟩

theorem admissible_zero {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : admissible F 0 :=
  ⟨le_rfl, zero_le_one, realizable_zero hF⟩

theorem admissible_bddAbove (F : ∀ i, KGraph k (C i)) :
    BddAbove {d | admissible F d} := ⟨1, fun _ ha => ha.2.1⟩

theorem admissible_nonempty {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : {d | admissible F d}.Nonempty :=
  ⟨0, admissible_zero hF⟩

theorem le_density {F : ∀ i, KGraph k (C i)} {d : ℝ} (hd : admissible F d) :
    d ≤ density F := le_csSup (admissible_bddAbove F) hd

theorem density_nonneg {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : 0 ≤ density F :=
  le_density (admissible_zero hF)

theorem density_le_one {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : density F ≤ 1 :=
  csSup_le (admissible_nonempty hF) (fun _ ha => ha.2.1)

theorem density_le {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (h : ∀ a, admissible F a → a ≤ d) : density F ≤ d :=
  csSup_le (admissible_nonempty hF) h

theorem exists_admissible_gt {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : d < density F) :
    ∃ a, admissible F a ∧ d < a :=
  (lt_csSup_iff (admissible_bddAbove F) (admissible_nonempty hF)).mp hd

theorem realizable_of_lt_density {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : d < density F) : realizable F d := by
  obtain ⟨a, ha, hda⟩ := exists_admissible_gt hF hd
  exact realizable_mono ha.2.2 hda.le

/-- Every strict surplus forces one forbidden member in all sufficiently large hosts. -/
theorem eventually_embeds {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : density F < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      d ≤ G.edgeDensity → ∃ i, Nonempty (Embedding (F i) G) := by
  have hnot : ¬ realizable F d := by
    intro hd
    exact (not_le_of_gt h) (le_density ⟨hd0, hd1, hd⟩)
  classical
  unfold realizable at hnot
  push Not at hnot
  obtain ⟨N, hN⟩ := hnot
  refine ⟨N, fun n hn G hG => ?_⟩
  by_contra hemb
  have hfree : FreeFamily F G := fun i hi => hemb ⟨i, hi⟩
  exact (not_le_of_gt (hN n hn G hfree)) hG

/-- The forcing threshold applies to every finite vertex type. -/
theorem eventually_embeds_finite {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : density F < d) :
    ∃ N : ℕ, ∀ (W : Type w) [DecidableEq W] [Fintype W] (G : KGraph k W),
      N ≤ Fintype.card W → d ≤ G.edgeDensity → ∃ i, Nonempty (Embedding (F i) G) := by
  obtain ⟨N, hN⟩ := eventually_embeds hd0 hd1 h
  refine ⟨N, ?_⟩
  intro W _ _ G hcard hG
  let e := Fintype.equivFin W
  obtain ⟨i, ⟨f⟩⟩ := hN (Fintype.card W) hcard (G.relabel e)
    (by simpa using hG)
  exact ⟨i, ⟨(G.relabelInverseEmbedding e).comp f⟩⟩

/-- Above one there are no hosts, so the forcing statement needs no cap on `d`. -/
theorem eventually_forces {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : density F < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      d ≤ G.edgeDensity → ∃ i, Nonempty (Embedding (F i) G) := by
  by_cases hd1 : d ≤ 1
  · exact eventually_embeds ((density_nonneg hF).trans hd.le) hd1 hd
  · refine ⟨0, fun _ _ G hG => ?_⟩
    exact (hd1 (hG.trans G.edgeDensity_le_one)).elim

/-- A forcing bound is an upper bound on ordinary Turán density. -/
theorem density_le_of_eventually_embeds {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      d ≤ G.edgeDensity → ∃ i, Nonempty (Embedding (F i) G)) : density F ≤ d := by
  apply density_le hF
  intro a ha
  by_contra hda
  obtain ⟨N, hN⟩ := h
  obtain ⟨n, hn, G, hfree, hG⟩ := ha.2.2 N
  obtain ⟨i, hi⟩ := hN n hn G ((lt_of_not_ge hda).le.trans hG)
  exact hfree i hi

/-- A uniform bound on all sufficiently large free hosts bounds the density. -/
theorem density_le_of_eventually_edgeDensity_le {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      FreeFamily F G → G.edgeDensity ≤ d) : density F ≤ d := by
  apply density_le hF
  intro a ha
  obtain ⟨N, hN⟩ := h
  obtain ⟨n, hn, G, hfree, hG⟩ := ha.2.2 N
  exact hG.trans (hN n hn G hfree)

/-- Approximating every smaller density by actual free hosts gives a lower bound. -/
theorem le_density_of_realizable_lt {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ d < a, realizable F d) : a ≤ density F := by
  by_contra hle
  obtain ⟨d, hdl, hda⟩ := exists_between (lt_of_not_ge hle)
  have had : admissible F d :=
    ⟨(density_nonneg hF).trans hdl.le, hda.le.trans ha, h d hda⟩
  exact (not_le_of_gt hdl) (le_density had)

end SingletonTransfer.OrdinaryDensity
