module

public import SingletonTransfer.Structure.InducedProfileMobius
public import SingletonTransfer.Structure.FiniteTestNormalization
public import SingletonTransfer.Structure.WeightedProfiles
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Genuine finite induced distributions determined by every limit profile -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open KGraph Palette WeightedKernel MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {k N : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

abbrev Edge (k : ℕ) (V : Type u) := {e : Finset V // e.card = k}

def graph (S : Finset (Edge k V)) : KGraph k V where
  edges := S.image Subtype.val
  uniform := by
    intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact a.property

def coordinates (G : KGraph k V) : Finset (Edge k V) :=
  Finset.univ.filter (fun e => e.val ∈ G.edges)

@[simp] theorem mem_coordinates (G : KGraph k V) (e : Edge k V) :
    e ∈ coordinates G ↔ e.val ∈ G.edges := by
  simp only [coordinates, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem coordinates_graph (S : Finset (Edge k V)) : coordinates (graph S) = S := by
  ext e
  rw [mem_coordinates]
  change e.val ∈ S.image Subtype.val ↔ e ∈ S
  exact Finset.mem_image.trans ⟨fun ⟨a, ha, he⟩ => (Subtype.ext he) ▸ ha,
    fun he => ⟨e, he, rfl⟩⟩

@[simp] theorem graph_coordinates (G : KGraph k V) : graph (coordinates G) = G := by
  apply KGraph.ext
  ext e
  change e ∈ (coordinates G).image Subtype.val ↔ e ∈ G.edges
  constructor
  · rintro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact (mem_coordinates G a).mp ha
  · intro he
    exact Finset.mem_image.mpr ⟨⟨e, G.uniform e he⟩,
      (mem_coordinates G _).mpr he, rfl⟩

def graphEquiv : Finset (Edge k V) ≃ KGraph k V where
  toFun := graph
  invFun := coordinates
  left_inv := coordinates_graph
  right_inv := graph_coordinates

/-- The actual graph obtained by pulling back a finite host along an
independent vertex map, recorded by its complete finite edge set. -/
def observation (G : KGraph k (Fin N)) (f : V → Fin N) : Finset (Edge k V) :=
  coordinates (G.clone f)

@[simp] theorem mem_observation (G : KGraph k (Fin N)) (f : V → Fin N) (e : Edge k V) :
    e ∈ observation G f ↔ e.val.image f ∈ G.edges := by
  simp only [observation, mem_coordinates, KGraph.mem_clone, e.property, true_and]

theorem subset_observation_iff_hom (G : KGraph k (Fin N)) (f : V → Fin N)
    (S : Finset (Edge k V)) :
    S ⊆ observation G f ↔ f ∈ homFunctions (graph S).toPalette G.toPalette := by
  constructor
  · intro h
    let H : KGraph.Hom (graph S) G := ⟨f, by
      intro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact (mem_observation G f a).mp (h ha)⟩
    exact mem_homFunctions.mpr H.toPalette.map_tuple
  · intro h e he
    apply (mem_observation G f e).mpr
    exact (KGraph.Hom.ofPalette ⟨f, mem_homFunctions.mp h⟩).map_edge _
      (Finset.mem_image.mpr ⟨e, he, rfl⟩)

/-- The inclusion--exclusion polynomial of the original hom profile. -/
def mass (p : HomProfile k) (A : Finset (Edge k V)) : ℝ :=
  atomWeight (fun S => (p (finiteTestOf (graph S)) : ℝ)) A

theorem continuous_mass (A : Finset (Edge k V)) : Continuous (fun p : HomProfile k => mass p A) := by
  unfold mass atomWeight
  apply continuous_finsetSum
  intro S _
  exact continuous_const.mul (continuous_profile_coordinate _)

theorem moment_finite (G : KGraph k (Fin N)) (hN : 0 < N)
    (S : Finset (Edge k V)) :
    finiteHomDensity (finiteTestOf (graph S)) G =
      mean (piWeight (fun _ : V => uniformFinWeight N))
        (fun f => if S ⊆ observation G f then (1 : ℝ) else 0) := by
  change homDensity ((graph S).relabel (Fintype.equivFin V)).toPalette
    G.toPalette (uniformFinWeight N) = _
  rw [Structure.homDensity_relabel _ _ _ (isProbabilityWeight_uniformFinWeight hN),
    homDensity_eq_mean]
  simp only [subset_observation_iff_hom]
  congr 2
  · exact Subsingleton.elim _ _
  · funext f
    by_cases hf : f ∈ homFunctions (graph S).toPalette G.toPalette
    · simp only [WeightedKernel.indicator, ite_eq_left hf]
    · simp only [WeightedKernel.indicator, ite_eq_right hf]

/-- For a finite profile the polynomial is exactly the genuine sampling
probability, with vertex collisions handled by the original clone graph. -/
theorem mass_finite (G : KGraph k (Fin N)) (hN : 0 < N)
    (A : Finset (Edge k V)) :
    mass (finiteHomProfile G hN) A =
      mean (piWeight (fun _ : V => uniformFinWeight N))
        (fun f => if A = observation G f then (1 : ℝ) else 0) := by
  unfold mass
  have hm : (fun S : Finset (Edge k V) =>
      (finiteHomProfile G hN (finiteTestOf (graph S)) : ℝ)) =
      (fun S => mean (piWeight (fun _ : V => uniformFinWeight N))
        (fun f => if S ⊆ observation G f then (1 : ℝ) else 0)) := by
    funext S
    exact moment_finite G hN S
  rw [hm]
  exact atomWeight_mean _ _ _

theorem mass_nonneg {p : HomProfile k} (hp : p ∈ limitProfiles k)
    (A : Finset (Edge k V)) : 0 ≤ mass p A := by
  have hc : IsClosed {p : HomProfile k | 0 ≤ mass p A} :=
    isClosed_le continuous_const (continuous_mass A)
  apply closure_minimal (t := {p : HomProfile k | 0 ≤ mass p A}) ?_ hc hp
  rintro p ⟨N, hN, G, rfl⟩
  change 0 ≤ mass (finiteHomProfile G hN) A
  rw [mass_finite G hN]
  exact mean_nonneg (isProbabilityWeight_pi (fun _ : V => isProbabilityWeight_uniformFinWeight hN)).1
    (fun f => by split_ifs <;> norm_num)

theorem sum_mass {p : HomProfile k} (hp : p ∈ limitProfiles k) :
    ∑ A : Finset (Edge k V), mass p A = 1 := by
  have hc : IsClosed {p : HomProfile k | ∑ A : Finset (Edge k V), mass p A = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun A _ => continuous_mass A)) continuous_const
  apply closure_minimal (t := {p : HomProfile k | ∑ A : Finset (Edge k V), mass p A = 1}) ?_ hc hp
  rintro p ⟨N, hN, G, rfl⟩
  change (∑ A : Finset (Edge k V), mass (finiteHomProfile G hN) A) = 1
  simp_rw [mass_finite G hN]
  rw [← mean_sum]
  have he (f : V → Fin N) :
      (∑ A : Finset (Edge k V), if A = observation G f then (1 : ℝ) else 0) = 1 := by simp
  simp_rw [he]
  exact mean_const (isProbabilityWeight_pi (fun _ : V => isProbabilityWeight_uniformFinWeight hN)) 1

theorem mass_probability {p : HomProfile k} (hp : p ∈ limitProfiles k) :
    IsProbabilityWeight (mass (V := V) p) := ⟨mass_nonneg hp, sum_mass hp⟩

end SingletonTransfer.Structure.InducedProfile
