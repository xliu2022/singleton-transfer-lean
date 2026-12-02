module

public import SingletonTransfer.Density.Codegree
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite extremal values and the limit bridge

`finiteDensity F n` is the supremum of normalized minimum-codegree bounds
attained by an `F`-free graph on exactly `n` vertices.  The cap at one only
specifies the harmless cases `n < 2`.

The final bridge is a theorem with an explicit finite sampling premise.  It
introduces no axiom: a concrete sampling proof must be supplied to obtain an
unconditional convergence theorem.
-/

@[expose] public section

namespace SingletonTransfer.CodegreeDensity

open ThreeGraph Filter

universe u
variable {V : Type u} [DecidableEq V]

def finiteAdmissible (F : ThreeGraph V) (n : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ ∃ G : ThreeGraph (Fin n), G.Free F ∧ G.HasMinCodegree (d * n)

noncomputable def finiteDensity (F : ThreeGraph V) (n : ℕ) : ℝ :=
  sSup {d | finiteAdmissible F n d}

theorem finiteAdmissible_zero {F : ThreeGraph V} (hF : F.edges.Nonempty) (n : ℕ) :
    finiteAdmissible F n 0 := by
  refine ⟨le_rfl, zero_le_one, ThreeGraph.empty (Fin n), empty_free hF _, ?_⟩
  simpa using ThreeGraph.hasMinCodegree_zero (ThreeGraph.empty (Fin n))

theorem finiteAdmissible_nonempty {F : ThreeGraph V} (hF : F.edges.Nonempty) (n : ℕ) :
    {d | finiteAdmissible F n d}.Nonempty := ⟨0, finiteAdmissible_zero hF n⟩

theorem finiteAdmissible_bddAbove (F : ThreeGraph V) (n : ℕ) :
    BddAbove {d | finiteAdmissible F n d} := ⟨1, fun _ hd => hd.2.1⟩

theorem le_finiteDensity {F : ThreeGraph V} {n : ℕ} {d : ℝ}
    (hd : finiteAdmissible F n d) : d ≤ finiteDensity F n :=
  le_csSup (finiteAdmissible_bddAbove F n) hd

theorem finiteDensity_nonneg {F : ThreeGraph V} (hF : F.edges.Nonempty) (n : ℕ) :
    0 ≤ finiteDensity F n := le_finiteDensity (finiteAdmissible_zero hF n)

theorem finiteDensity_le_one {F : ThreeGraph V} (hF : F.edges.Nonempty) (n : ℕ) :
    finiteDensity F n ≤ 1 := csSup_le (finiteAdmissible_nonempty hF n) (fun _ hd => hd.2.1)

/-- The upper half of convergence needs only the threshold definition. -/
theorem eventually_finiteDensity_le {F : ThreeGraph V} (hF : F.edges.Nonempty)
    {d : ℝ} (hd : density F < d) :
    ∀ᶠ n : ℕ in atTop, finiteDensity F n ≤ d := by
  by_cases h1 : 1 ≤ d
  · exact Filter.Eventually.of_forall (fun n => (finiteDensity_le_one hF n).trans h1)
  have hd0 : 0 ≤ d := (density_nonneg hF).trans hd.le
  obtain ⟨N, hN⟩ := eventually_embeds hd0 (le_of_not_ge h1) hd
  filter_upwards [eventually_ge_atTop N] with n hn
  apply csSup_le (finiteAdmissible_nonempty hF n)
  intro a ha
  by_contra hnle
  have hda : d ≤ a := (lt_of_not_ge hnle).le
  obtain ⟨G, hfree, hG⟩ := ha.2.2
  exact hfree (hN n hn G (hG.mono (mul_le_mul_of_nonneg_right hda (Nat.cast_nonneg n))))

/-- The precise finite sampling statement used by the extremal-limit proof. -/
def SamplingStatement : Prop :=
  ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : ThreeGraph (Fin n),
        G.HasMinCodegree (a * n) →
        ∃ H : ThreeGraph (Fin m), Nonempty (Embedding H G) ∧
          H.HasMinCodegree ((a - ε) * m)

/-- Sampling upgrades arbitrarily large lower-bound hosts to hosts of every large order. -/
theorem eventually_lt_finiteDensity_of_sampling (sampling : SamplingStatement)
    {F : ThreeGraph V} (hF : F.edges.Nonempty) {d : ℝ} (hd : d < density F) :
    ∀ᶠ n : ℕ in atTop, d < finiteDensity F n := by
  obtain ⟨a, ha, hda⟩ := exists_admissible_gt hF hd
  let ε : ℝ := (a - d) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M, hM⟩ := sampling a ha.1 ha.2.1 ε hε
  filter_upwards [eventually_ge_atTop M] with m hm
  obtain ⟨N, hN⟩ := hM m hm
  obtain ⟨n, hn, G, hfree, hG⟩ := ha.2.2 N
  obtain ⟨H, ⟨f⟩, hH⟩ := hN n hn G hG
  have hHfree : H.Free F := by
    rintro ⟨g⟩
    exact hfree ⟨f.comp g⟩
  have hbound : a - ε ≤ finiteDensity F m := by
    by_cases hnonneg : 0 ≤ a - ε
    · apply le_finiteDensity
      refine ⟨hnonneg, ?_, H, hHfree, hH⟩
      linarith [ha.2.1]
    · exact (le_of_not_ge hnonneg).trans (finiteDensity_nonneg hF m)
  have hdaε : d < a - ε := by dsimp [ε]; linarith
  exact hdaε.trans_le hbound

/-- The codegree limit equals the threshold once the finite sampling theorem is supplied. -/
theorem tendsto_finiteDensity_of_sampling (sampling : SamplingStatement)
    {F : ThreeGraph V} (hF : F.edges.Nonempty) :
    Tendsto (finiteDensity F) atTop (nhds (density F)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact eventually_lt_finiteDensity_of_sampling sampling hF ha
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    filter_upwards [eventually_finiteDensity_le hF hc] with n hn
    exact hn.trans_lt hcb

end SingletonTransfer.CodegreeDensity
