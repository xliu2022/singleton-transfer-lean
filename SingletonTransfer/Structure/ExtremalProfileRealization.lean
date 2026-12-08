module

public import SingletonTransfer.Structure.FiniteProfileRealization
public import SingletonTransfer.Structure.ExtremalProfiles
public import SingletonTransfer.Structure.ForbiddenProduct
public import SingletonTransfer.Structure.CleanupEdit
public import SingletonTransfer.Structure.EditHomDensity

/-!
# Finite hom-free realization of every forbidden-free limit profile

The finite removal theorem and positivity under homomorphisms suffice here.
No representation of a finite limit by a measurable kernel is used.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {ι : Type u} [Fintype ι]

/-- Every forbidden-free finite-limit profile is approached by actual
homomorphism-free finite graphs of increasing orders. -/
theorem exists_homFree_approximating_sequence_of_profile
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {p : HomProfile k} (hp : p ∈ limitProfiles k)
    (hfree : ∀ i, (p (F i) : ℝ) = 0) :
    ∃ (N : ℕ → ℕ) (B : (j : ℕ) → KGraph k (Fin (N j))),
      (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
      (∀ j, HomFreeFamily (fun i => (F i).2) (B j)) ∧
      ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (B j))
        atTop (nhds (p A : ℝ)) := by
  obtain ⟨N, G, hpos, hN, hlim⟩ := exists_finite_approximating_sequence hp
  let h := forbiddenOrder (fun i => Fin (F i).1)
  have hsize : ∀ i, Fintype.card (Fin (F i).1) ≤ h := order_le_forbiddenOrder
  have hzero (a : HomImageIndex (fun i => (F i).2) h) :
      (p ⟨a.val.1.val, homImageFamily (fun i => (F i).2) h a⟩ : ℝ) = 0 := by
    obtain ⟨i, ⟨f⟩⟩ := a.property
    apply le_antisymm _ (p _).property.1
    by_contra hbad
    have hpos := profile_positive_of_hom (F i)
      ⟨a.val.1.val, homImageFamily (fun i => (F i).2) h a⟩ f hp (lt_of_not_ge hbad)
    rw [hfree i] at hpos
    exact (lt_irrefl 0) hpos
  have hcounts (a : HomImageIndex (fun i => (F i).2) h) :
      Tendsto (fun j => homCountDensity
        (homImageFamily (fun i => (F i).2) h a) (G j)) atTop (nhds 0) := by
    have ht := hlim ⟨a.val.1.val, homImageFamily (fun i => (F i).2) h a⟩
    rw [hzero a] at ht
    apply ht.congr
    intro j
    exact finiteHomDensity_eq_homCountDensity
      ⟨a.val.1.val, homImageFamily (fun i => (F i).2) h a⟩ (G j)
  let B := fun j => homFreeCoreOn (fun i => (F i).2) hF (G j)
  have hNcard : Tendsto (fun j => Fintype.card (Fin (N j))) atTop atTop := by
    simpa only [Fintype.card_fin] using hN
  have hdel₀ := tendsto_homFreeCoreOn_deletion_of_homCounts
    (fun i => (F i).2) hk hF hsize (fun j => Fin (N j)) G hNcard hcounts
  have hdel := hdel₀.const_mul (k.factorial : ℝ)
  have he (j : ℕ) : labeledEditDistance (G j) (B j) =
      (k.factorial : ℝ) * (((G j).edges \ (B j).edges).card : ℝ) / (N j : ℝ)^k :=
    labeledEditDistance_eq_deletion (G j) (B j)
      (homFreeCoreOn_spec (fun i => (F i).2) hF (G j)).1
  have hl : Tendsto (fun j => labeledEditDistance (G j) (B j)) atTop (nhds 0) := by
    simpa only [he, Fintype.card_fin, B, mul_div_assoc, mul_zero] using hdel
  have hd : Tendsto (fun j => editDistance (G j) (B j)) atTop (nhds 0) :=
    squeeze_zero (fun j => editDistance_nonneg _ _)
      (fun j => editDistance_le_labeled _ _) hl
  refine ⟨N, B, hpos, hN,
    fun j => (homFreeCoreOn_spec (fun i => (F i).2) hF (G j)).2.1, ?_⟩
  exact fun A => tendsto_finiteHomDensity_of_editDistance A N G B hN hd (hlim A)

/-- Thus every point of the full extremal profile space is realized by a
near-extremal sequence, even without any measurable inverse representation. -/
theorem exists_nearExtremal_approximating_sequence_of_profile
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    {p : HomProfile k} (hp : p ∈ extremalProfiles F) :
    ∃ (N : ℕ → ℕ) (B : (j : ℕ) → KGraph k (Fin (N j))),
      (∀ j, 0 < N j) ∧ NearExtremal (fun i => (F i).2) N B ∧
      (∀ j, HomFreeFamily (fun i => (F i).2) (B j)) ∧
      ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (B j))
        atTop (nhds (p A : ℝ)) := by
  obtain ⟨N, B, hpos, hN, hfree, hlim⟩ :=
    exists_homFree_approximating_sequence_of_profile F hk hF hp.1 hp.2.1
  refine ⟨N, B, hpos, ⟨hN, fun j => (hfree j).free, ?_⟩, hfree, hlim⟩
  simpa only [finiteHomDensity_edgeTest, hp.2.2] using hlim (edgeTest k)

end SingletonTransfer.Structure
