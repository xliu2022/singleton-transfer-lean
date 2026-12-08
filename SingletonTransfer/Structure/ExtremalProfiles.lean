module

public import SingletonTransfer.Structure.HomProfiles
public import SingletonTransfer.Structure.NearExtremal
public import SingletonTransfer.Density.OrdinaryExtremal
public import SingletonTransfer.Weighted.DenseSamples
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Forbidden-free and extremal limit profiles

The forbidden coordinates vanish for limits of genuinely forbidden-free
finite graphs: every homomorphism into such a graph must have a collision.
The birthday bound makes the resulting error tend to zero.  Actual finite
extremizers, chosen at each order, supply nonempty compact spaces of extremal
profiles.  No measurable representation theorem is assumed here.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Filter KGraph WeightedKernel
open scoped Topology

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-- The one-edge test, including all its `k` vertices. -/
def edgeGraph (k : ℕ) : KGraph k (Fin k) where
  edges := {Finset.univ}
  uniform := by
    intro e he
    have he' : e = Finset.univ := Finset.mem_singleton.mp he
    simp [he']

def edgeTest (k : ℕ) : FiniteGraph k := ⟨k, edgeGraph k⟩

theorem homFunctions_edgeGraph {n : ℕ} (G : KGraph k (Fin n)) :
    Palette.homFunctions (edgeGraph k).toPalette G.toPalette = G.toPalette.tuples := by
  ext f
  rw [Palette.mem_homFunctions]
  constructor
  · intro hf
    have hid : (id : Fin k → Fin k) ∈ (edgeGraph k).toPalette.tuples := by
      simp [mem_toPalette, edgeGraph, tupleEdge]
    simpa only [Function.comp_id] using hf id hid
  · intro hf t ht
    have ht' : tupleEdge t = Finset.univ := by
      simpa only [mem_toPalette, edgeGraph, Finset.mem_singleton] using ht
    rw [mem_toPalette, tupleEdge_comp, ht']
    exact mem_toPalette.mp hf

/-- The one-edge homomorphism coordinate is exactly the paper's normalization. -/
theorem finiteHomDensity_edgeTest {n : ℕ} (G : KGraph k (Fin n)) :
    finiteHomDensity (edgeTest k) G = G.uniformValue := by
  change mass (piWeight fun _ : Fin k => uniformFinWeight n)
    (Palette.homFunctions (edgeGraph k).toPalette G.toPalette) = _
  rw [homFunctions_edgeGraph]
  simp [mass, piWeight, uniformFinWeight, uniformValue, Palette.weightedValue]

/-- The only surviving homomorphisms from a forbidden graph identify vertices. -/
theorem finiteHomDensity_le_collision_of_free {n : ℕ} (A : FiniteGraph k)
    (G : KGraph k (Fin n)) (hn : 0 < n) (hG : G.Free A.2) :
    finiteHomDensity A G ≤ (A.1.choose 2 : ℝ) / (n : ℝ) := by
  have hsub : Palette.homFunctions A.2.toPalette G.toPalette ⊆
      Finset.univ.filter (fun f : Fin A.1 → Fin n => ¬ Function.Injective f) := by
    intro f hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hinj
    let φ : Hom A.2 G := Hom.ofPalette ⟨f, Palette.mem_homFunctions.mp hf⟩
    exact hG ⟨{ φ with injective := hinj }⟩
  exact (mass_mono (isProbabilityWeight_pi
    (fun _ : Fin A.1 => isProbabilityWeight_uniformFinWeight hn)).1 hsub).trans
      (mass_noninjective_uniform_samples_le A.1 n hn)

/-- Every forbidden coordinate tends to zero, even before hom-free cleanup. -/
theorem tendsto_finiteHomDensity_zero_of_free (A : FiniteGraph k)
    (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hG : ∀ j, (G j).Free A.2) :
    Tendsto (fun j => finiteHomDensity A (G j)) atTop (nhds 0) := by
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun j => Palette.homDensity_nonneg _ _ (fun _ => by
      simp only [uniformFinWeight]; positivity))
    _ ((tendsto_const_div_atTop_nhds_zero_nat (A.1.choose 2 : ℝ)).comp hn)
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  exact finiteHomDensity_le_collision_of_free A (G j) (by omega) (hG j)

/-- Edge density and the normalized Lagrangian density have the same limit. -/
theorem tendsto_uniformValue_of_edgeDensity (n : ℕ → ℕ)
    (G : (j : ℕ) → KGraph k (Fin (n j))) (hn : Tendsto n atTop atTop)
    {a : ℝ} (hp : Tendsto (fun j => (G j).edgeDensity) atTop (nhds a)) :
    Tendsto (fun j => (G j).uniformValue) atTop (nhds a) := by
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (k.choose 2 : ℝ)).comp hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hp.sub herr) hp
  · filter_upwards [hn.eventually (eventually_ge_atTop (max k 1))] with j hj
    simpa only [Fintype.card_fin] using
      (G j).edgeDensity_sub_choose_div_le_uniformValue
        (by simpa only [Fintype.card_fin] using (show 0 < n j by omega))
        (by simpa only [Fintype.card_fin] using (show k ≤ n j by omega))
  · filter_upwards [hn.eventually (eventually_ge_atTop (max k 1))] with j hj
    exact (G j).uniformValue_le_edgeDensity (by simpa using (show 0 < n j by omega))
      (by simpa using (show k ≤ n j by omega))

universe u
variable {ι : Type u} (F : ι → FiniteGraph k)

/-- A closed definition on realizable profiles; equality is all finite densities. -/
def extremalProfiles : Set (HomProfile k) :=
  {p | p ∈ limitProfiles k ∧ (∀ i, (p (F i) : ℝ) = 0) ∧
    (p (edgeTest k) : ℝ) = OrdinaryDensity.density (fun i => (F i).2)}

theorem isClosed_extremalProfiles : IsClosed (extremalProfiles F) := by
  have heq : extremalProfiles F = limitProfiles k ∩
      (⋂ i, {p : HomProfile k | (p (F i) : ℝ) = 0}) ∩
      {p : HomProfile k | (p (edgeTest k) : ℝ) =
        OrdinaryDensity.density (fun i => (F i).2)} := by
    ext p
    simp only [extremalProfiles, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [heq]
  exact (isClosed_closure.inter
    (isClosed_iInter fun i => isClosed_eq (continuous_profile_coordinate (F i))
      continuous_const)).inter
    (isClosed_eq (continuous_profile_coordinate (edgeTest k)) continuous_const)

theorem isCompact_extremalProfiles : IsCompact (extremalProfiles F) :=
  (isClosed_extremalProfiles F).isCompact

/-- Every convergent near-extremal sequence has an extremal profile. -/
theorem mem_extremalProfiles_of_nearExtremal {n : ℕ → ℕ}
    {G : (j : ℕ) → KGraph k (Fin (n j))}
    (hG : NearExtremal (fun i => (F i).2) n G) {p : HomProfile k}
    (hp : p ∈ limitProfiles k)
    (ht : ∀ A, Tendsto (fun j => finiteHomDensity A (G j)) atTop (nhds (p A : ℝ))) :
    p ∈ extremalProfiles F := by
  refine ⟨hp, ?_, ?_⟩
  · intro i
    exact tendsto_nhds_unique (ht (F i))
      (tendsto_finiteHomDensity_zero_of_free (F i) n G hG.1 (fun j => hG.2.1 j i))
  · apply tendsto_nhds_unique (ht (edgeTest k))
    simpa only [finiteHomDensity_edgeTest] using hG.2.2

/-- A concrete extremizer is selected at every order. -/
def extremizer (hF : ∀ i, ((F i).2).edges.Nonempty) (n : ℕ) : KGraph k (Fin n) :=
  Classical.choose (OrdinaryDensity.finiteDensity_attained hF n)

theorem extremizer_spec (hF : ∀ i, ((F i).2).edges.Nonempty) (n : ℕ) :
    FreeFamily (fun i => (F i).2) (extremizer F hF n) ∧
      (extremizer F hF n).edgeDensity =
        OrdinaryDensity.finiteDensity (fun i => (F i).2) n :=
  Classical.choose_spec (OrdinaryDensity.finiteDensity_attained hF n)

theorem extremizer_nearExtremal (hF : ∀ i, ((F i).2).edges.Nonempty) :
    NearExtremal (fun i => (F i).2) id (extremizer F hF) := by
  refine ⟨tendsto_id, fun n => (extremizer_spec F hF n).1, ?_⟩
  apply tendsto_uniformValue_of_edgeDensity id (extremizer F hF) tendsto_id
  simpa only [(extremizer_spec F hF _).2] using OrdinaryDensity.tendsto_finiteDensity hF

/-- The extremal profile space is nonempty, from actual finite extremizers. -/
theorem extremalProfiles_nonempty (hF : ∀ i, ((F i).2).edges.Nonempty) :
    (extremalProfiles F).Nonempty := by
  obtain ⟨p, hp, φ, hφ, ht⟩ := exists_homDensity_subsequence
    (fun j => j + 1) (fun j => extremizer F hF (j + 1)) (fun j => by omega)
  refine ⟨p, mem_extremalProfiles_of_nearExtremal F ?_ hp ht⟩
  have hn : Tendsto (fun j => φ j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  refine ⟨hn, fun j => (extremizer_spec F hF (φ j + 1)).1, ?_⟩
  exact (extremizer_nearExtremal F hF).2.2.comp hn

end SingletonTransfer.Structure
