module

public import SingletonTransfer.Structure.PairMomentPattern
public import SingletonTransfer.Structure.WeightedProfiles

/-!
# Exact finite mixed moments of edges and pair degrees

An original edge pattern supplies the product of edge indicators.  Repeating
a pair in the list of attachments supplies any desired power of its pair
degree.  The finite sum is exactly one ordinary homomorphism density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph WeightedKernel Palette Filter
open scoped BigOperators Topology

universe u v
attribute [local instance] Classical.propDecidable

variable {m n : ℕ} {U : Type u} {T : Type v}
  [Fintype U] [Fintype T] [DecidableEq U] [DecidableEq T]

/-- Average of the original edge indicators times one normalized pair degree
for each attachment.  Repeated attachments encode arbitrary powers. -/
def finitePairMoment (A : KGraph (m + 2) U) (left right : T → U)
    (G : KGraph (m + 2) (Fin n)) : ℝ :=
  (∑ f ∈ homFunctions A.toPalette G.toPalette,
    ∏ i : T, normalizedPairDegree G (f (left i)) (f (right i))) /
      (n : ℝ) ^ Fintype.card U

/-- Exact normalization of the finite completion-count identity. -/
theorem homDensity_pairMomentPattern (A : KGraph (m + 2) U)
    (left right : T → U) (hpair : ∀ i, left i ≠ right i)
    (G : KGraph (m + 2) (Fin n)) :
    homDensity (pairMomentPattern A left right hpair).toPalette G.toPalette
        (uniformFinWeight n) = finitePairMoment A left right G := by
  rw [homDensity_uniformFin, card_homFunctions_pairMomentPattern]
  simp only [PairMomentVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_sum, Nat.cast_prod, Nat.cast_mul]
  unfold finitePairMoment normalizedPairDegree
  simp only [Nat.add_sub_cancel_right, Fintype.card_fin, div_mul_eq_mul_div]
  simp_rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Finset.sum_div, div_div, pow_add]
  congr 1
  rw [← pow_mul, Nat.mul_comm m (Fintype.card T)]
  ring

/-- The actual simple test graph, with a standard finite vertex set. -/
def pairMomentTest (A : KGraph (m + 2) U) (left right : T → U)
    (hpair : ∀ i, left i ≠ right i) : FiniteGraph (m + 2) :=
  ⟨Fintype.card (PairMomentVertex U T m),
    (pairMomentPattern A left right hpair).relabel (Fintype.equivFin _)⟩

/-- Finite version of the mixed-moment expansion in Lemma 4.1.  This is an
identity for an explicitly constructed finite graph, not a limiting assumption. -/
theorem finiteHomDensity_pairMomentTest (A : KGraph (m + 2) U)
    (left right : T → U) (hpair : ∀ i, left i ≠ right i)
    (G : KGraph (m + 2) (Fin n)) (hn : 0 < n) :
    finiteHomDensity (pairMomentTest A left right hpair) G =
      finitePairMoment A left right G := by
  unfold finiteHomDensity pairMomentTest
  rw [homDensity_relabel _ _ _ (isProbabilityWeight_uniformFinWeight hn)]
  exact homDensity_pairMomentPattern A left right hpair G

/-- Convergence of all ordinary finite homomorphism densities entails
convergence of every finite mixed moment of edges and pair degrees. -/
theorem tendsto_finitePairMoment_of_homDensities
    (A : KGraph (m + 2) U) (left right : T → U) (hpair : ∀ i, left i ≠ right i)
    (n : ℕ → ℕ) (G : (j : ℕ) → KGraph (m + 2) (Fin (n j)))
    (hn : Tendsto n atTop atTop) (p : FiniteGraph (m + 2) → ℝ)
    (hp : ∀ B, Tendsto (fun j => finiteHomDensity B (G j)) atTop (nhds (p B))) :
    Tendsto (fun j => finitePairMoment A left right (G j)) atTop
      (nhds (p (pairMomentTest A left right hpair))) := by
  apply (hp (pairMomentTest A left right hpair)).congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  exact finiteHomDensity_pairMomentTest A left right hpair (G j) (by omega)

end SingletonTransfer.Structure
