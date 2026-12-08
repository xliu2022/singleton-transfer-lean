module

public import SingletonTransfer.Hypergraph.EdgeDensity
public import SingletonTransfer.Palette.HomDensitySource
public import SingletonTransfer.Palette.BlowupEmbeddings
public import SingletonTransfer.Weighted.IndependentSets
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Sequences

/-!
# Homomorphism-density profiles of finite hypergraphs

The product of the density intervals is compact and first countable because
finite labelled hypergraphs form a countable type.  Thus every sequence has a
subsequence converging in all homomorphism densities, without first invoking
a measurable hypergraphon representation.  Representation by a hypergraphon
is a separate theorem; it is not assumed or asserted in this file.

Blowup inequalities give a quantitative positivity-transfer theorem on the
closure of the finite profiles.  This proves the profile version of the
positivity assertion in Lemma 2.1 directly from the finite theory.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Filter KGraph WeightedKernel
open scoped Topology

attribute [local instance] Classical.propDecidable

/-- All finite labelled `k`-graphs, retaining isolated vertices. -/
def FiniteGraph (k : ℕ) := Σ n : ℕ, KGraph k (Fin n)

instance (k : ℕ) : Countable (FiniteGraph k) := by
  unfold FiniteGraph
  infer_instance

/-- Homomorphism density uses independent uniform vertex maps. -/
def finiteHomDensity {k n : ℕ} (A : FiniteGraph k) (G : KGraph k (Fin n)) : ℝ :=
  Palette.homDensity A.2.toPalette G.toPalette (uniformFinWeight n)

theorem finiteHomDensity_mem_Icc {k n : ℕ} (A : FiniteGraph k)
    (G : KGraph k (Fin n)) (hn : 0 < n) :
    finiteHomDensity A G ∈ Set.Icc (0 : ℝ) 1 := by
  have hμ := isProbabilityWeight_uniformFinWeight hn
  exact ⟨Palette.homDensity_nonneg _ _ hμ.1,
    mass_le_one (isProbabilityWeight_pi (fun _ : Fin A.1 => hμ)) _⟩

/-- Equality of profiles means equality of every finite homomorphism density. -/
abbrev HomProfile (k : ℕ) := FiniteGraph k → Set.Icc (0 : ℝ) 1

def finiteHomProfile {k n : ℕ} (G : KGraph k (Fin n)) (hn : 0 < n) : HomProfile k :=
  fun A => ⟨finiteHomDensity A G, finiteHomDensity_mem_Icc A G hn⟩

def finiteProfiles (k : ℕ) : Set (HomProfile k) :=
  {p | ∃ (n : ℕ) (hn : 0 < n) (G : KGraph k (Fin n)), finiteHomProfile G hn = p}

/-- Realizable homomorphism profiles as a closed subset of the coordinate cube.
No kernel representation is included in this definition. -/
def limitProfiles (k : ℕ) : Set (HomProfile k) := closure (finiteProfiles k)

theorem isCompact_limitProfiles (k : ℕ) : IsCompact (limitProfiles k) :=
  isClosed_closure.isCompact

theorem finiteHomProfile_mem_limitProfiles {k n : ℕ}
    (G : KGraph k (Fin n)) (hn : 0 < n) : finiteHomProfile G hn ∈ limitProfiles k :=
  subset_closure ⟨n, hn, G, rfl⟩

theorem continuous_profile_coordinate {k : ℕ} (A : FiniteGraph k) :
    Continuous (fun p : HomProfile k => (p A : ℝ)) :=
  continuous_subtype_val.comp (continuous_apply A)

/-- Every positive-order sequence admits one subsequence on which all finite
homomorphism densities converge simultaneously. -/
theorem exists_homDensity_subsequence {k : ℕ} (n : ℕ → ℕ)
    (G : (j : ℕ) → KGraph k (Fin (n j))) (hn : ∀ j, 0 < n j) :
    ∃ p : HomProfile k, p ∈ limitProfiles k ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ ∀ A : FiniteGraph k,
        Tendsto (fun j => finiteHomDensity A (G (φ j))) atTop (nhds (p A : ℝ)) := by
  obtain ⟨p, φ, hφ, hp⟩ :=
    CompactSpace.tendsto_subseq (fun j => finiteHomProfile (G j) (hn j))
  have hmem : p ∈ limitProfiles k :=
    isClosed_closure.mem_of_tendsto hp
      (Filter.Eventually.of_forall fun j =>
        finiteHomProfile_mem_limitProfiles (G (φ j)) (hn (φ j)))
  refine ⟨p, hmem, φ, hφ, ?_⟩
  intro A
  exact ((continuous_profile_coordinate A).tendsto p).comp hp

/-- A finite quantitative form of positivity transfer along any homomorphism.
The exponent is uniform in the target host. -/
theorem finiteHomDensity_pow_le_of_hom {k n : ℕ}
    (A B : FiniteGraph k) (f : Hom A.2 B.2)
    (G : KGraph k (Fin n)) (hn : 0 < n) :
    finiteHomDensity B G ^ ((max 1 A.1) ^ B.1) ≤ finiteHomDensity A G := by
  let L := max 1 A.1
  have hL : 0 < L := (by decide : 0 < 1).trans_le (le_max_left _ _)
  have hμ := isProbabilityWeight_uniformFinWeight hn
  obtain ⟨e⟩ := (f.toPalette).nonempty_embedding_blowup
    (L := L) (by simpa only [Fintype.card_fin] using (le_max_right 1 A.1))
  have hlow := Palette.homDensity_blowup_lower_finite B.2.toPalette
    B.2.toPalette_rainbow G.toPalette hL hμ
  have hupp := Palette.homDensity_le_of_embedding e G.toPalette hμ
  simpa only [finiteHomDensity, Fintype.card_fin, L] using hlow.trans hupp

/-- The finite inequality persists on the entire compact space of limit
profiles by closedness, with no representation theorem supplied as a premise. -/
theorem profile_pow_le_of_hom {k : ℕ} (A B : FiniteGraph k)
    (f : Hom A.2 B.2) {p : HomProfile k} (hp : p ∈ limitProfiles k) :
    (p B : ℝ) ^ ((max 1 A.1) ^ B.1) ≤ (p A : ℝ) := by
  have hclosed : IsClosed {p : HomProfile k |
      (p B : ℝ) ^ ((max 1 A.1) ^ B.1) ≤ (p A : ℝ)} :=
    isClosed_le ((continuous_profile_coordinate B).pow _) (continuous_profile_coordinate A)
  apply closure_minimal (t := {p : HomProfile k |
    (p B : ℝ) ^ ((max 1 A.1) ^ B.1) ≤ (p A : ℝ)}) ?_ hclosed hp
  rintro p ⟨n, hn, G, rfl⟩
  exact finiteHomDensity_pow_le_of_hom A B f G hn

/-- Positive density pulls backwards along homomorphisms in every realizable
limit profile. -/
theorem profile_positive_of_hom {k : ℕ} (A B : FiniteGraph k)
    (f : Hom A.2 B.2) {p : HomProfile k} (hp : p ∈ limitProfiles k)
    (hB : 0 < (p B : ℝ)) : 0 < (p A : ℝ) :=
  (pow_pos hB _).trans_le (profile_pow_le_of_hom A B f hp)

end SingletonTransfer.Structure
