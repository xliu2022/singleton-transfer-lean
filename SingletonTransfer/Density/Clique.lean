module

public import SingletonTransfer.Hypergraph.CliqueTests
public import SingletonTransfer.Density.Uniform

/-!
# Uniform density tested on unordered cliques

Clique density counts unordered edges and uses one lower-uniform graph for
all coordinate sets. Coordinate-test density implies this density, with the
exact division of the additive error by `k!`. Repeated tuples in a coordinate
domain increase the lower bound and require no additional collision error.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u

variable {k r : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Every lower-uniform graph supplies a clique set with the required
unordered edge density, with additive error measured against `n^k`. -/
def CliqueDense (G : KGraph k V) (r : ℕ) (d η : ℝ) : Prop :=
  ∀ L : KGraph r V,
    d * ((L.cliqueGraph k).edges.card : ℝ) - η * (Fintype.card V : ℝ) ^ k ≤
      ((G.cliqueRestriction L).edges.card : ℝ)

theorem CliqueDense.mono {G : KGraph k V} {d d' η η' : ℝ}
    (hG : G.CliqueDense r d η) (hd : d' ≤ d) (hη : η ≤ η') :
    G.CliqueDense r d' η' := by
  intro L
  have hd' := mul_le_mul_of_nonneg_right hd
    (Nat.cast_nonneg (L.cliqueGraph k).edges.card : (0 : ℝ) ≤ _)
  have hη' := mul_le_mul_of_nonneg_right hη
    (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) k)
  linarith [hG L]

/-- Nonpositive density imposes no condition when the error is nonnegative. -/
theorem cliqueDense_of_nonpos (G : KGraph k V) (r : ℕ) {d η : ℝ}
    (hd : d ≤ 0) (hη : 0 ≤ η) : G.CliqueDense r d η := by
  intro L
  have hd' := mul_nonpos_of_nonpos_of_nonneg hd
    (Nat.cast_nonneg (L.cliqueGraph k).edges.card : (0 : ℝ) ≤ _)
  have hη' := mul_nonneg hη (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) k)
  have he : (0 : ℝ) ≤ (G.cliqueRestriction L).edges.card := Nat.cast_nonneg _
  linarith

theorem cliqueDense_zero (G : KGraph k V) (r : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    G.CliqueDense r 0 η := G.cliqueDense_of_nonpos r le_rfl hη

/-- Coordinate tests give the clique lower bound with the exact factorial
normalization. The statement includes `r=0` and `k=0`. -/
theorem TestDense.cliqueDense {G : KGraph k V} {d η : ℝ}
    (hG : G.TestDense (TestSystem.layer k r) d η) (hd : 0 ≤ d) :
    G.CliqueDense r d (η / (k.factorial : ℝ)) := by
  intro L
  have htest := hG (L.cliqueTests k)
  rw [edgeCount_cliqueTests, Nat.cast_mul] at htest
  have hdom : (k.factorial : ℝ) * ((L.cliqueGraph k).edges.card : ℝ) ≤
      ((TestSystem.domain (TestSystem.layer k r) (L.cliqueTests k)).card : ℝ) := by
    exact_mod_cast L.factorial_mul_clique_card_le_domain k
  have hmul := mul_le_mul_of_nonneg_left hdom hd
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hn : ((d * ((L.cliqueGraph k).edges.card : ℝ) -
      η / (k.factorial : ℝ) * (Fintype.card V : ℝ) ^ k) * k.factorial) =
      d * ((k.factorial : ℝ) * (L.cliqueGraph k).edges.card) -
        η * (Fintype.card V : ℝ) ^ k := by
    field_simp
  apply (mul_le_mul_iff_left₀ hf).mp
  rw [hn]
  nlinarith

/-- In particular the complete `(k-2)` coordinate layer implies the
clique-density convention used in the reduced-hypergraph upper bound. -/
theorem TestDense.completeLayer_cliqueDense {G : KGraph k V} {d η : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer k) d η) (hd : 0 ≤ d) :
    G.CliqueDense (k - 2) d (η / (k.factorial : ℝ)) :=
  hG.cliqueDense hd

end SingletonTransfer.KGraph

namespace SingletonTransfer.CliqueDensity

universe u v

variable {k r : ℕ} {ι : Type u} {C : ι → Type v}

/-- Actual arbitrarily large free hosts satisfying every unordered clique
test at every positive error tolerance. -/
def realizable (F : ∀ i, KGraph k (C i)) (r : ℕ) (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n),
    KGraph.FreeFamily F G ∧ G.CliqueDense r d η

def admissible (F : ∀ i, KGraph k (C i)) (r : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ realizable F r d

/-- The clique-test Turán density is defined from actual unordered counts. -/
noncomputable def density (F : ∀ i, KGraph k (C i)) (r : ℕ) : ℝ :=
  sSup {d | admissible F r d}

theorem admissible_bddAbove (F : ∀ i, KGraph k (C i)) (r : ℕ) :
    BddAbove {d | admissible F r d} := ⟨1, fun _ hd => hd.2.1⟩

theorem le_density {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (hd : admissible F r d) : d ≤ density F r :=
  le_csSup (admissible_bddAbove F r) hd

theorem realizable_mono {F : ∀ i, KGraph k (C i)} {a b : ℝ}
    (ha : realizable F r a) (hba : b ≤ a) : realizable F r b := by
  intro η hη N
  obtain ⟨n, hn, G, hfree, hG⟩ := ha η hη N
  exact ⟨n, hn, G, hfree, hG.mono hba le_rfl⟩

theorem realizable_zero {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (r : ℕ) : realizable F r 0 := by
  intro η hη N
  exact ⟨N, le_rfl, KGraph.empty k (Fin N), KGraph.empty_freeFamily F hF,
    (KGraph.empty k (Fin N)).cliqueDense_zero r hη.le⟩

theorem admissible_zero {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (r : ℕ) : admissible F r 0 :=
  ⟨le_rfl, zero_le_one, realizable_zero hF r⟩

theorem admissible_nonempty {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (r : ℕ) :
    {d | admissible F r d}.Nonempty := ⟨0, admissible_zero hF r⟩

theorem density_nonneg {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (r : ℕ) : 0 ≤ density F r :=
  le_density (admissible_zero hF r)

theorem density_le {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ}
    (h : ∀ d, admissible F r d → d ≤ a) : density F r ≤ a :=
  csSup_le (admissible_nonempty hF r) h

theorem density_le_one {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (r : ℕ) : density F r ≤ 1 :=
  density_le hF (fun _ hd => hd.2.1)

theorem realizable_of_lt_density {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : d < density F r) :
    realizable F r d := by
  obtain ⟨a, ha, hda⟩ :=
    (lt_csSup_iff (admissible_bddAbove F r) (admissible_nonempty hF r)).mp hd
  exact realizable_mono ha.2.2 hda.le

/-- Rescaling the arbitrary error tolerance removes the finite `k!`
normalization when passing to realizability. -/
theorem realizable_of_testRealizable {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (hd : 0 ≤ d) (h : TestDensity.realizable F (TestSystem.layer k r) d) :
    realizable F r d := by
  intro η hη N
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  obtain ⟨n, hn, G, hfree, hG⟩ := h (η * k.factorial) (mul_pos hη hf) N
  refine ⟨n, hn, G, hfree, ?_⟩
  simpa only [mul_div_cancel_right₀ _ (ne_of_gt hf)] using hG.cliqueDense hd

theorem admissible_of_testAdmissible {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (hd : TestDensity.admissible F (TestSystem.layer k r) d) :
    admissible F r d :=
  ⟨hd.1, hd.2.1, realizable_of_testRealizable hd.1 hd.2.2⟩

/-- The coordinate-test parameter is at most the corresponding unordered
clique-test parameter. -/
theorem testDensity_le {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) :
    TestDensity.density F (TestSystem.layer k r) ≤ density F r := by
  apply TestDensity.density_le hF
  intro d hd
  exact le_density (admissible_of_testAdmissible hd)

/-- The actual complete-layer uniform parameter fits the clique-density
input of the hypergraph regularity route. -/
theorem uniformDensity_le {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) :
    UniformDensity.density F ≤ density F (k - 2) := testDensity_le hF

end SingletonTransfer.CliqueDensity
