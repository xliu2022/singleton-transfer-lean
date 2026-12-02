module

public import SingletonTransfer.Hypergraph.TestSystem
public import SingletonTransfer.Density.Ordinary
public import Mathlib.Tactic.Linarith

/-!
# Density defined by coordinate tests

The definition counts actual ordered edges in every coordinate-test domain.
Its error is measured against the full ambient tuple count, as in the paper.
The asymptotic parameter uses arbitrarily large forbidden-free finite hosts
at every positive error tolerance.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Every coordinate-test domain has the prescribed lower edge density,
with additive error normalized by the full ambient tuple count. -/
def TestDense (G : KGraph k V) (S : TestSystem k) (d η : ℝ) : Prop :=
  ∀ Q : TestSystem.Relations S V,
    d * (TestSystem.domain S Q).card - η * (Fintype.card V : ℝ) ^ k ≤
      TestSystem.edgeCount G S Q

theorem TestDense.mono {G : KGraph k V} {S : TestSystem k} {d d' η η' : ℝ}
    (hG : G.TestDense S d η) (hd : d' ≤ d) (hη : η ≤ η') :
    G.TestDense S d' η' := by
  intro Q
  have hc : (0 : ℝ) ≤ (TestSystem.domain S Q).card := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
  have hd' := mul_le_mul_of_nonneg_right hd hc
  have hη' := mul_le_mul_of_nonneg_right hη hn
  linarith [hG Q]

theorem TestDense.mono_density {G : KGraph k V} {S : TestSystem k} {d d' η : ℝ}
    (hG : G.TestDense S d η) (hd : d' ≤ d) : G.TestDense S d' η :=
  hG.mono hd le_rfl

theorem TestDense.mono_error {G : KGraph k V} {S : TestSystem k} {d η η' : ℝ}
    (hG : G.TestDense S d η) (hη : η ≤ η') : G.TestDense S d η' :=
  hG.mono le_rfl hη

theorem testDense_of_nonpos (G : KGraph k V) (S : TestSystem k)
    {d η : ℝ} (hd : d ≤ 0) (hη : 0 ≤ η) : G.TestDense S d η := by
  intro Q
  have hc : (0 : ℝ) ≤ (TestSystem.domain S Q).card := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
  have he : (0 : ℝ) ≤ TestSystem.edgeCount G S Q := Nat.cast_nonneg _
  have hd' := mul_nonpos_of_nonpos_of_nonneg hd hc
  have hη' := mul_nonneg hη hn
  linarith

theorem testDense_zero (G : KGraph k V) (S : TestSystem k)
    {η : ℝ} (hη : 0 ≤ η) : G.TestDense S 0 η :=
  G.testDense_of_nonpos S le_rfl hη

/-- A larger coordinate set can impose all tests supported on it. -/
theorem TestDense.of_support {G : KGraph k V} {S T : TestSystem k} {d η : ℝ}
    (hG : G.TestDense T d η) (hST : ∀ U ∈ S, ∃ W ∈ T, U ⊆ W) :
    G.TestDense S d η := by
  intro Q
  simpa only [TestSystem.domain_lift Q hST, TestSystem.edgeCount_lift G Q hST]
    using hG (Q.lift T)

theorem TestDense.of_subset {G : KGraph k V} {S T : TestSystem k} {d η : ℝ}
    (hG : G.TestDense T d η) (hST : S ⊆ T) : G.TestDense S d η :=
  hG.of_support (fun U hU => ⟨U, hST hU, Finset.Subset.refl _⟩)

theorem testDense_iff_of_same_support (G : KGraph k V) {S T : TestSystem k}
    (hST : ∀ U ∈ S, ∃ W ∈ T, U ⊆ W)
    (hTS : ∀ U ∈ T, ∃ W ∈ S, U ⊆ W) (d η : ℝ) :
    G.TestDense S d η ↔ G.TestDense T d η :=
  ⟨fun h => h.of_support hTS, fun h => h.of_support hST⟩

/-- Choosing every test relation to be full recovers a global ordered-edge bound. -/
theorem TestDense.ordered_count {G : KGraph k V} {S : TestSystem k} {d η : ℝ}
    (hG : G.TestDense S d η) :
    d * (Fintype.card V : ℝ) ^ k - η * (Fintype.card V : ℝ) ^ k ≤
      G.toPalette.tuples.card := by
  simpa only [TestSystem.domain_full, TestSystem.edgeCount_full,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    using hG (TestSystem.Relations.full S)

/-- With no coordinate tests the only effective test is the entire tuple space. -/
theorem testDense_empty_iff (G : KGraph k V) (d η : ℝ) :
    G.TestDense ∅ d η ↔
      d * (Fintype.card V : ℝ) ^ k - η * (Fintype.card V : ℝ) ^ k ≤
        G.toPalette.tuples.card := by
  constructor
  · exact TestDense.ordered_count
  · intro h Q
    simpa only [TestSystem.domain_empty, TestSystem.edgeCount_empty,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

theorem ordered_count_eq_uniformValue_mul (G : KGraph k V)
    (hn : 0 < Fintype.card V) :
    (G.toPalette.tuples.card : ℝ) = G.uniformValue * (Fintype.card V : ℝ) ^ k := by
  rw [G.uniformValue_eq, div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))]
  exact_mod_cast G.card_toPalette

theorem TestDense.uniformValue_lower {G : KGraph k V} {S : TestSystem k}
    {d η : ℝ} (hG : G.TestDense S d η) (hn : 0 < Fintype.card V) :
    d ≤ G.uniformValue + η := by
  have h := hG.ordered_count
  rw [G.ordered_count_eq_uniformValue_mul hn] at h
  have hp : (0 : ℝ) < (Fintype.card V : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) _
  have h' : (d - η) * (Fintype.card V : ℝ) ^ k ≤
      G.uniformValue * (Fintype.card V : ℝ) ^ k := by nlinarith
  have := (mul_le_mul_iff_left₀ hp).mp h'
  linarith

theorem testDense_empty_iff_uniformValue (G : KGraph k V)
    (hn : 0 < Fintype.card V) (d η : ℝ) :
    G.TestDense ∅ d η ↔ d ≤ G.uniformValue + η := by
  constructor
  · exact fun h => h.uniformValue_lower hn
  · intro h
    apply (G.testDense_empty_iff d η).mpr
    rw [G.ordered_count_eq_uniformValue_mul hn]
    have h' : d - η ≤ G.uniformValue := by linarith
    have := mul_le_mul_of_nonneg_right h'
      (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) k)
    nlinarith

end SingletonTransfer.KGraph

namespace SingletonTransfer.TestDensity

open KGraph

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- At every positive error tolerance there are arbitrarily large actual
forbidden-free hosts satisfying all coordinate tests. -/
def realizable (F : ∀ i, KGraph k (C i)) (S : TestSystem k) (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n),
    FreeFamily F G ∧ G.TestDense S d η

def admissible (F : ∀ i, KGraph k (C i)) (S : TestSystem k) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ realizable F S d

/-- The coordinate-test Turán density defined by actual finite hosts. -/
noncomputable def density (F : ∀ i, KGraph k (C i)) (S : TestSystem k) : ℝ :=
  sSup {d | admissible F S d}

theorem realizable_mono {F : ∀ i, KGraph k (C i)} {S : TestSystem k} {a b : ℝ}
    (ha : realizable F S a) (hba : b ≤ a) : realizable F S b := by
  intro η hη N
  obtain ⟨n, hn, G, hfree, hG⟩ := ha η hη N
  exact ⟨n, hn, G, hfree, hG.mono_density hba⟩

theorem admissible_mono {F : ∀ i, KGraph k (C i)} {S : TestSystem k} {a b : ℝ}
    (ha : admissible F S a) (hb : 0 ≤ b) (hba : b ≤ a) : admissible F S b :=
  ⟨hb, hba.trans ha.2.1, realizable_mono ha.2.2 hba⟩

theorem realizable_of_support {F : ∀ i, KGraph k (C i)} {S T : TestSystem k} {d : ℝ}
    (h : realizable F T d) (hST : ∀ U ∈ S, ∃ W ∈ T, U ⊆ W) :
    realizable F S d := by
  intro η hη N
  obtain ⟨n, hn, G, hfree, hG⟩ := h η hη N
  exact ⟨n, hn, G, hfree, hG.of_support hST⟩

theorem realizable_zero {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) : realizable F S 0 := by
  intro η hη N
  exact ⟨N, le_rfl, KGraph.empty k (Fin N), empty_freeFamily F hF,
    (KGraph.empty k (Fin N)).testDense_zero S hη.le⟩

theorem admissible_zero {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) : admissible F S 0 :=
  ⟨le_rfl, zero_le_one, realizable_zero hF S⟩

theorem admissible_bddAbove (F : ∀ i, KGraph k (C i)) (S : TestSystem k) :
    BddAbove {d | admissible F S d} := ⟨1, fun _ ha => ha.2.1⟩

theorem admissible_nonempty {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) :
    {d | admissible F S d}.Nonempty := ⟨0, admissible_zero hF S⟩

theorem le_density {F : ∀ i, KGraph k (C i)} {S : TestSystem k} {d : ℝ}
    (hd : admissible F S d) : d ≤ density F S :=
  le_csSup (admissible_bddAbove F S) hd

theorem density_nonneg {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) : 0 ≤ density F S :=
  le_density (admissible_zero hF S)

theorem density_le_one {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) : density F S ≤ 1 :=
  csSup_le (admissible_nonempty hF S) (fun _ ha => ha.2.1)

theorem density_le {F : ∀ i, KGraph k (C i)} {S : TestSystem k}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (h : ∀ a, admissible F S a → a ≤ d) : density F S ≤ d :=
  csSup_le (admissible_nonempty hF S) h

theorem density_le_of_support {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {S T : TestSystem k}
    (hST : ∀ U ∈ S, ∃ W ∈ T, U ⊆ W) : density F T ≤ density F S := by
  apply density_le hF
  intro d hd
  exact le_density ⟨hd.1, hd.2.1, realizable_of_support hd.2.2 hST⟩

theorem density_eq_of_same_support {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {S T : TestSystem k}
    (hST : ∀ U ∈ S, ∃ W ∈ T, U ⊆ W)
    (hTS : ∀ U ∈ T, ∃ W ∈ S, U ⊆ W) : density F S = density F T :=
  le_antisymm (density_le_of_support hF hTS) (density_le_of_support hF hST)

theorem exists_admissible_gt {F : ∀ i, KGraph k (C i)} {S : TestSystem k}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : d < density F S) :
    ∃ a, admissible F S a ∧ d < a :=
  (lt_csSup_iff (admissible_bddAbove F S) (admissible_nonempty hF S)).mp hd

theorem realizable_of_lt_density {F : ∀ i, KGraph k (C i)} {S : TestSystem k}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : d < density F S) :
    realizable F S d := by
  obtain ⟨a, ha, hda⟩ := exists_admissible_gt hF hd
  exact realizable_mono ha.2.2 hda.le

/-- A realization of every strict lower density gives a lower bound on the
actual coordinate-test parameter. -/
theorem le_density_of_realizable_lt {F : ∀ i, KGraph k (C i)} {S : TestSystem k}
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ d < a, realizable F S d) : a ≤ density F S := by
  by_contra hle
  obtain ⟨d, hdl, hda⟩ := exists_between (lt_of_not_ge hle)
  have had : admissible F S d :=
    ⟨(density_nonneg hF S).trans hdl.le, hda.le.trans ha, h d hda⟩
  exact (not_le_of_gt hdl) (le_density had)

/-- A strict density surplus forces a forbidden copy for some fixed error
tolerance in every sufficiently large host. -/
theorem eventually_embeds {F : ∀ i, KGraph k (C i)} {S : TestSystem k} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : density F S < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      G.TestDense S d η → ∃ i, Nonempty (Embedding (F i) G) := by
  classical
  have hnot : ¬ realizable F S d := by
    intro hd
    exact (not_le_of_gt h) (le_density ⟨hd0, hd1, hd⟩)
  unfold realizable at hnot
  push Not at hnot
  obtain ⟨η, hη, N, hN⟩ := hnot
  refine ⟨η, hη, N, ?_⟩
  intro n hn G hG
  by_contra hemb
  have hfree : FreeFamily F G := fun i hi => hemb ⟨i, hi⟩
  exact hN n hn G hfree hG

/-- Every coordinate-test density is at most ordinary Turán density. -/
theorem density_le_ordinary {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) :
    density F S ≤ OrdinaryDensity.density F := by
  apply density_le hF
  intro a ha
  apply OrdinaryDensity.le_density_of_realizable_lt hF ha.2.1
  intro d hd N
  obtain ⟨n, hn, G, hfree, hG⟩ :=
    ha.2.2 ((a - d) / 2) (by linarith) (max N (max k 1))
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnk : k ≤ n := (le_max_left k 1).trans ((le_max_right _ _).trans hn)
  have hnpos : 0 < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    have := (le_max_right k 1).trans ((le_max_right N (max k 1)).trans hn)
    omega
  have hvalue := hG.uniformValue_lower hnpos
  have hcompare := G.uniformValue_le_edgeDensity hnpos (by simpa using hnk)
  exact ⟨n, hnN, G, hfree, by linarith⟩

end SingletonTransfer.TestDensity
