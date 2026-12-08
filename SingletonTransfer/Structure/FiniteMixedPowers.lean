module

public import SingletonTransfer.Structure.FiniteMixedMoments
public import SingletonTransfer.Structure.EditHomDensity

/-!
# Arbitrary finite mixed powers

Zero powers discard an edge condition.  Positive powers of an edge indicator
are again that indicator.  Pair-degree powers are realized by separate fresh
blocks.  Thus every monomial in the finite edge and pair-degree arrays has an
explicit ordinary finite hypergraph as its exact test.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology

universe u v
attribute [local instance] Classical.propDecidable
variable {m n : ℕ} {U : Type u} {T : Type v}
  [Fintype U] [Fintype T] [DecidableEq U] [DecidableEq T]

omit [Fintype U] [Fintype T] [DecidableEq T] in
/-- Retain exactly the edges whose indicator appears to positive power. -/
def positivePowerPattern (A : KGraph (m + 2) U) (powers : Finset U → ℕ) :
    KGraph (m + 2) U where
  edges := A.edges.filter (fun e => powers e ≠ 0)
  uniform := fun _ he => A.uniform _ (Finset.mem_filter.mp he).1

omit [Fintype T] [DecidableEq T] in
theorem edge_power_product_eq_indicator (A : KGraph (m + 2) U)
    (powers : Finset U → ℕ) (G : KGraph (m + 2) (Fin n)) (f : U → Fin n) :
    (∏ e ∈ A.edges, (if e.image f ∈ G.edges then (1 : ℝ) else 0) ^ powers e) =
      if f ∈ homFunctions (positivePowerPattern A powers).toPalette G.toPalette
      then 1 else 0 := by
  by_cases hf : f ∈ homFunctions (positivePowerPattern A powers).toPalette G.toPalette
  · rw [ite_eq_left hf]
    apply Finset.prod_eq_one
    intro e he
    by_cases hp : powers e = 0
    · simp [hp]
    · have hmap := (mem_homFunctions_toPalette_iff _ _ f).mp hf e
        (Finset.mem_filter.mpr ⟨he, hp⟩)
      simp only [ite_eq_left hmap, one_pow]
  · rw [ite_eq_right hf]
    have hbad : ∃ e ∈ (positivePowerPattern A powers).edges, e.image f ∉ G.edges := by
      by_contra! hall
      exact hf ((mem_homFunctions_toPalette_iff _ _ f).mpr hall)
    obtain ⟨e, he, hmap⟩ := hbad
    obtain ⟨heA, hp⟩ := Finset.mem_filter.mp he
    exact Finset.prod_eq_zero heA (by simp only [ite_eq_right hmap, zero_pow hp])

/-- A mixed monomial averaged over independent uniform original vertices. -/
def finiteMixedMoment (A : KGraph (m + 2) U) (edgePowers : Finset U → ℕ)
    (left right : T → U) (pairPowers : T → ℕ) (G : KGraph (m + 2) (Fin n)) : ℝ :=
  (∑ f : U → Fin n,
    (∏ e ∈ A.edges, (if e.image f ∈ G.edges then (1 : ℝ) else 0) ^ edgePowers e) *
    (∏ i : T, normalizedPairDegree G (f (left i)) (f (right i)) ^ pairPowers i)) /
      (n : ℝ) ^ Fintype.card U

/-- The test graph for all prescribed edge and pair-degree exponents. -/
def mixedMomentTest (A : KGraph (m + 2) U) (edgePowers : Finset U → ℕ)
    (left right : T → U) (pairPowers : T → ℕ) (hpair : ∀ i, left i ≠ right i) :
    FiniteGraph (m + 2) :=
  pairMomentTest (positivePowerPattern A edgePowers)
    (fun i : Σ t : T, Fin (pairPowers t) => left i.1)
    (fun i : Σ t : T, Fin (pairPowers t) => right i.1)
    (fun i => hpair i.1)

omit [DecidableEq T] in
/-- Repeated independent completion blocks give exactly the corresponding
integer powers of normalized pair degrees. -/
theorem finitePairMoment_replicate (A : KGraph (m + 2) U)
    (left right : T → U) (pairPowers : T → ℕ) (G : KGraph (m + 2) (Fin n)) :
    finitePairMoment A (fun i : Σ t : T, Fin (pairPowers t) => left i.1)
        (fun i : Σ t : T, Fin (pairPowers t) => right i.1) G =
      (∑ f ∈ homFunctions A.toPalette G.toPalette,
        ∏ i : T, normalizedPairDegree G (f (left i)) (f (right i)) ^ pairPowers i) /
          (n : ℝ) ^ Fintype.card U := by
  unfold finitePairMoment
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every finite mixed moment from Lemma 4.1 is exactly a finite ordinary
homomorphism density, with no approximation error. -/
theorem finiteHomDensity_mixedMomentTest (A : KGraph (m + 2) U)
    (edgePowers : Finset U → ℕ) (left right : T → U) (pairPowers : T → ℕ)
    (hpair : ∀ i, left i ≠ right i) (G : KGraph (m + 2) (Fin n)) (hn : 0 < n) :
    finiteHomDensity (mixedMomentTest A edgePowers left right pairPowers hpair) G =
      finiteMixedMoment A edgePowers left right pairPowers G := by
  unfold mixedMomentTest
  rw [finiteHomDensity_pairMomentTest _ _ _ _ G hn, finitePairMoment_replicate]
  unfold finiteMixedMoment
  congr 1
  simp_rw [edge_power_product_eq_indicator]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Ordinary homomorphism convergence determines all these mixed moments. -/
theorem tendsto_finiteMixedMoment_of_homDensities
    (A : KGraph (m + 2) U) (edgePowers : Finset U → ℕ)
    (left right : T → U) (pairPowers : T → ℕ) (hpair : ∀ i, left i ≠ right i)
    (n : ℕ → ℕ) (G : (j : ℕ) → KGraph (m + 2) (Fin (n j)))
    (hn : Tendsto n atTop atTop) (p : FiniteGraph (m + 2) → ℝ)
    (hp : ∀ B, Tendsto (fun j => finiteHomDensity B (G j)) atTop (nhds (p B))) :
    Tendsto (fun j => finiteMixedMoment A edgePowers left right pairPowers (G j)) atTop
      (nhds (p (mixedMomentTest A edgePowers left right pairPowers hpair))) := by
  apply (hp (mixedMomentTest A edgePowers left right pairPowers hpair)).congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  exact finiteHomDensity_mixedMomentTest A edgePowers left right pairPowers hpair
    (G j) (by omega)

/-- Vanishing edit distance preserves every edge/pair-degree mixed moment. -/
theorem tendsto_finiteMixedMoment_of_editDistance
    (A : KGraph (m + 2) U) (edgePowers : Finset U → ℕ)
    (left right : T → U) (pairPowers : T → ℕ) (hpair : ∀ i, left i ≠ right i)
    (n : ℕ → ℕ) (G H : (j : ℕ) → KGraph (m + 2) (Fin (n j)))
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun j => editDistance (G j) (H j)) atTop (nhds 0))
    {a : ℝ}
    (hG : Tendsto (fun j => finiteMixedMoment A edgePowers left right pairPowers (G j))
      atTop (nhds a)) :
    Tendsto (fun j => finiteMixedMoment A edgePowers left right pairPowers (H j))
      atTop (nhds a) := by
  let B := mixedMomentTest A edgePowers left right pairPowers hpair
  have hG' : Tendsto (fun j => finiteHomDensity B (G j)) atTop (nhds a) := by
    apply hG.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact (finiteHomDensity_mixedMomentTest A edgePowers left right pairPowers hpair
      (G j) (by omega)).symm
  apply (tendsto_finiteHomDensity_of_editDistance B n G H hn hd hG').congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  exact finiteHomDensity_mixedMomentTest A edgePowers left right pairPowers hpair
    (H j) (by omega)

end SingletonTransfer.Structure
