module

public import SingletonTransfer.Structure.HomProfiles
public import SingletonTransfer.Structure.HomCountCleanup
public import SingletonTransfer.Palette.HomDensityWeights

/-! # Every finite-limit profile is approached at increasing finite orders

This is a statement about actual finite graphs, not a measurable
representation theorem. Equal blowups preserve every homomorphism density
exactly and allow the orders of a closure-approximating sequence to grow.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Palette WeightedKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {U : Type u} {V : Type v}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem homCountDensity_eq_palette (A : KGraph k U) (G : KGraph k V) :
    homCountDensity A G = Palette.homDensity A.toPalette G.toPalette
      (fun _ => (1 : ℝ) / Fintype.card V) := by
  simp only [homCountDensity, Palette.homDensity, mass, piWeight, Finset.prod_const,
    Finset.card_univ, one_div_pow, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem homCountDensity_blowup (A : KGraph k U) (G : KGraph k V)
    {L : ℕ} (hL : 0 < L) : homCountDensity A (G.blowup L) = homCountDensity A G := by
  rw [homCountDensity_eq_palette, homCountDensity_eq_palette, toPalette_blowup]
  have hw : (fun _ : V × Fin L => (1 : ℝ) / Fintype.card (V × Fin L)) =
      splitWeight L (fun _ : V => (1 : ℝ) / Fintype.card V) := by
    funext x
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, splitWeight]
    rw [div_div]
  rw [hw, Palette.blowup, Palette.homDensity_clone, pushWeight_splitWeight _ hL]

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open KGraph Palette WeightedKernel Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

variable {k n : ℕ}

theorem finiteHomDensity_eq_homCountDensity (A : FiniteGraph k)
    (G : KGraph k (Fin n)) : finiteHomDensity A G = homCountDensity A.2 G := by
  rw [homCountDensity_eq_palette]
  simp only [finiteHomDensity, Fintype.card_fin]
  rfl

/-- A genuine equal blowup, with a canonical finite labelling. -/
def expandedFiniteGraph (G : KGraph k (Fin n)) (L : ℕ) : KGraph k (Fin (n * L)) :=
  (G.blowup L).relabel finProdFinEquiv

theorem finiteHomDensity_expandedFiniteGraph (A : FiniteGraph k)
    (G : KGraph k (Fin n)) {L : ℕ} (hL : 0 < L) :
    finiteHomDensity A (expandedFiniteGraph G L) = finiteHomDensity A G := by
  rw [finiteHomDensity_eq_homCountDensity, finiteHomDensity_eq_homCountDensity,
    expandedFiniteGraph, homCountDensity_relabel_host, homCountDensity_blowup _ _ hL]

/-- Every point in the closure of the finite profiles has an actual finite
graph sequence of orders tending to infinity with precisely that limit. -/
theorem exists_finite_approximating_sequence {p : HomProfile k} (hp : p ∈ limitProfiles k) :
    ∃ (N : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (N j))),
      (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
      ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
        atTop (nhds (p A : ℝ)) := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp hp
  choose n hn G hG using hx
  let N : ℕ → ℕ := fun j => n j * (j + 1)
  let B : (j : ℕ) → KGraph k (Fin (N j)) :=
    fun j => expandedFiniteGraph (G j) (j + 1)
  refine ⟨N, B, fun j => Nat.mul_pos (hn j) (by omega), ?_, ?_⟩
  · apply tendsto_atTop_mono (f := fun j : ℕ => j + 1) _ (tendsto_add_atTop_nat 1)
    intro j
    exact Nat.le_mul_of_pos_left (j + 1) (hn j)
  · intro A
    have hA := ((continuous_profile_coordinate A).tendsto p).comp ht
    apply hA.congr
    intro j
    change (x j A : ℝ) = finiteHomDensity A (B j)
    rw [← hG j]
    change finiteHomDensity A (G j) = finiteHomDensity A (expandedFiniteGraph (G j) (j + 1))
    exact (finiteHomDensity_expandedFiniteGraph A (G j) (by omega)).symm

end SingletonTransfer.Structure
