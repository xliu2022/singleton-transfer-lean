module

public import SingletonTransfer.Density.Ordinary
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Ordinary extremal edge numbers and their limit

Double-counting pairs consisting of an edge and an `m`-vertex set gives the
exact average edge density of induced subgraphs. Thus the normalized extremal
edge counts decrease once the order is at least the uniformity, and converge
to the ordinary Turán density defined by arbitrarily large free hosts.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators

universe u

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Each edge belongs to exactly `choose(n-k,m-k)` induced `m`-vertex hosts. -/
theorem sum_card_edges_induce (G : KGraph k V) (m : ℕ) (hkm : k ≤ m) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard m, (G.induce S).edges.card =
      G.edges.card * (Fintype.card V - k).choose (m - k) := by
  simp only [card_edges_induce]
  calc
    ∑ S ∈ (Finset.univ : Finset V).powersetCard m,
        (G.edges.filter (· ⊆ S)).card =
      ∑ e ∈ G.edges, (((Finset.univ : Finset V).powersetCard m).filter (e ⊆ ·)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
    _ = ∑ _ ∈ G.edges, (Fintype.card V - k).choose (m - k) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.card_filter_powersetCard_subset e Finset.univ m
        (Finset.subset_univ e) (by simpa only [G.uniform e he] using hkm),
        Finset.card_univ, G.uniform e he]
    _ = _ := by simp

/-- The mean of all induced `m`-vertex densities is the original density. -/
theorem sum_edgeDensity_induce (G : KGraph k V) {m : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card V) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard m, (G.induce S).edgeDensity =
      ((Fintype.card V).choose m : ℝ) * G.edgeDensity := by
  have hmpos : (0 : ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hnpos : (0 : ℝ) < (Fintype.card V).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hmn))
  calc
    ∑ S ∈ (Finset.univ : Finset V).powersetCard m, (G.induce S).edgeDensity =
        (∑ S ∈ (Finset.univ : Finset V).powersetCard m,
          ((G.induce S).edges.card : ℝ)) / (m.choose k : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S hS
      simp only [edgeDensity, Fintype.card_coe,
        (Finset.mem_powersetCard.mp hS).2]
    _ = (G.edges.card : ℝ) * ((Fintype.card V - k).choose (m - k) : ℝ) /
        (m.choose k : ℝ) := by
      rw [← Nat.cast_sum, G.sum_card_edges_induce m hkm, Nat.cast_mul]
    _ = ((Fintype.card V).choose m : ℝ) * G.edgeDensity := by
      have hchoose : ((Fintype.card V).choose m : ℝ) * (m.choose k : ℝ) =
          ((Fintype.card V).choose k : ℝ) *
            ((Fintype.card V - k).choose (m - k) : ℝ) := by
        exact_mod_cast (Nat.choose_mul (n := Fintype.card V) hkm)
      rw [edgeDensity]
      field_simp
      nlinarith [congrArg (fun x : ℝ => (G.edges.card : ℝ) * x) hchoose]

/-- Some induced host of every smaller eligible order has at least the old density. -/
theorem exists_induce_edgeDensity_ge (G : KGraph k V) {m : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = m ∧ G.edgeDensity ≤ (G.induce S).edgeDensity := by
  classical
  by_contra h
  push Not at h
  have hnonempty : ((Finset.univ : Finset V).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hmn)
  have hsum := Finset.sum_lt_sum_of_nonempty hnonempty
    (fun S hS => h S (Finset.mem_powersetCard.mp hS).2)
  rw [G.sum_edgeDensity_induce hkm hmn] at hsum
  simp at hsum

end SingletonTransfer.KGraph

namespace SingletonTransfer.OrdinaryDensity

open KGraph Filter

universe u v

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- The finite set of edge counts of actual free graphs on `Fin n`. -/
def achievableEdgeCounts (F : ∀ i, KGraph k (C i)) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (FreeFamily F)).image
    (fun G : KGraph k (Fin n) => G.edges.card)

@[simp] theorem mem_achievableEdgeCounts {F : ∀ i, KGraph k (C i)} {n j : ℕ} :
    j ∈ achievableEdgeCounts F n ↔
      ∃ G : KGraph k (Fin n), FreeFamily F G ∧ G.edges.card = j := by
  classical
  simp [achievableEdgeCounts]

/-- The ordinary integer extremal edge number. -/
def extremalNumber (F : ∀ i, KGraph k (C i)) (n : ℕ) : ℕ :=
  (achievableEdgeCounts F n).sup id

theorem achievableEdgeCounts_nonempty {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (n : ℕ) : (achievableEdgeCounts F n).Nonempty :=
  ⟨0, mem_achievableEdgeCounts.mpr
    ⟨KGraph.empty k (Fin n), empty_freeFamily F hF, rfl⟩⟩

theorem extremalNumber_le_choose (F : ∀ i, KGraph k (C i)) (n : ℕ) :
    extremalNumber F n ≤ n.choose k := by
  apply Finset.sup_le
  intro j hj
  obtain ⟨G, _, rfl⟩ := mem_achievableEdgeCounts.mp hj
  simpa using G.edges_card_le_choose

theorem le_extremalNumber {F : ∀ i, KGraph k (C i)} {n : ℕ}
    (G : KGraph k (Fin n)) (hG : FreeFamily F G) : G.edges.card ≤ extremalNumber F n :=
  Finset.le_sup (f := id) (mem_achievableEdgeCounts.mpr ⟨G, hG, rfl⟩)

/-- The maximum is attained by a concrete free graph. -/
theorem extremalNumber_attained {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (n : ℕ) :
    ∃ G : KGraph k (Fin n), FreeFamily F G ∧ G.edges.card = extremalNumber F n := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup (achievableEdgeCounts F n)
    (achievableEdgeCounts_nonempty hF n) id
  have heq' : extremalNumber F n = j := heq
  rw [heq']
  exact mem_achievableEdgeCounts.mp hj

/-- The usual normalized extremal edge count; it is zero when `n < k`. -/
def finiteDensity (F : ∀ i, KGraph k (C i)) (n : ℕ) : ℝ :=
  (extremalNumber F n : ℝ) / n.choose k

theorem finiteDensity_nonneg (F : ∀ i, KGraph k (C i)) (n : ℕ) :
    0 ≤ finiteDensity F n := by
  unfold finiteDensity
  positivity

theorem finiteDensity_le_one (F : ∀ i, KGraph k (C i)) (n : ℕ) :
    finiteDensity F n ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast extremalNumber_le_choose F n) (Nat.cast_nonneg _)

theorem edgeDensity_le_finiteDensity {F : ∀ i, KGraph k (C i)} {n : ℕ}
    (G : KGraph k (Fin n)) (hG : FreeFamily F G) : G.edgeDensity ≤ finiteDensity F n := by
  simp only [edgeDensity, Fintype.card_fin, finiteDensity]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n.choose k) : (0 : ℝ) ≤ _)
  exact_mod_cast le_extremalNumber G hG

theorem finiteDensity_attained {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (n : ℕ) :
    ∃ G : KGraph k (Fin n), FreeFamily F G ∧ G.edgeDensity = finiteDensity F n := by
  obtain ⟨G, hG, hcard⟩ := extremalNumber_attained hF n
  refine ⟨G, hG, ?_⟩
  simp only [edgeDensity, Fintype.card_fin, hcard, finiteDensity]

/-- Normalized ordinary extremal numbers decrease from order `k` onward. -/
theorem finiteDensity_antitone {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    finiteDensity F n ≤ finiteDensity F m := by
  obtain ⟨G, hfree, hG⟩ := finiteDensity_attained hF n
  obtain ⟨S, hS, hd⟩ := G.exists_induce_edgeDensity_ge hkm (by simpa using hmn)
  let e : S ≃ Fin m := Finset.equivFinOfCardEq hS
  let H : KGraph k (Fin m) := (G.induce S).relabel e
  have hH : FreeFamily F H := (freeFamily_relabel e).mpr (hfree.induce S)
  have hdH : H.edgeDensity = (G.induce S).edgeDensity := edgeDensity_relabel _ e
  rw [← hG]
  exact hd.trans (hdH ▸ edgeDensity_le_finiteDensity H hH)

/-- Every normalized finite extremal value of order at least `k` bounds the density below. -/
theorem density_le_finiteDensity {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {m : ℕ} (hkm : k ≤ m) :
    density F ≤ finiteDensity F m := by
  apply density_le hF
  intro a ha
  obtain ⟨n, hmn, G, hfree, hG⟩ := ha.2.2 m
  exact hG.trans ((edgeDensity_le_finiteDensity G hfree).trans
    (finiteDensity_antitone hF hkm hmn))

/-- The defining forcing property supplies the upper half of convergence. -/
theorem eventually_finiteDensity_lt {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : density F < d) :
    ∀ᶠ n : ℕ in atTop, finiteDensity F n < d := by
  obtain ⟨N, hN⟩ := eventually_forces hF hd
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨G, hfree, hG⟩ := finiteDensity_attained hF n
  by_contra hnd
  obtain ⟨i, hi⟩ := hN n hn G (by simpa only [hG] using le_of_not_gt hnd)
  exact hfree i hi

/-- The ordinary normalized extremal edge counts converge to the ordinary Turán density. -/
theorem tendsto_finiteDensity {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) :
    Tendsto (finiteDensity F) atTop (nhds (density F)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop k] with n hn
    exact ha.trans_le (density_le_finiteDensity hF hn)
  · intro b hb
    exact eventually_finiteDensity_lt hF hb

/-- The standard Turán-density limit, with its integer extremal numerator explicit. -/
theorem tendsto_extremalNumber_div_choose {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) :
    Tendsto (fun n : ℕ => (extremalNumber F n : ℝ) / n.choose k)
      atTop (nhds (density F)) :=
  tendsto_finiteDensity hF

end SingletonTransfer.OrdinaryDensity
