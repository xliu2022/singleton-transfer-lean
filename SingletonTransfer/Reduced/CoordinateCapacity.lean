module

public import SingletonTransfer.Reduced.CoordinateContraction
public import SingletonTransfer.Reduced.FixedCapacity
public import SingletonTransfer.Palette.CoordinateClassCapacity
public import SingletonTransfer.Palette.CoordinateDegreeWeights

/-!
# The coordinate-capacity bound for arbitrary reduced class sizes

The degree-preserving contraction fixes the common class size before Ramsey
homogenization. The resulting palette is deficient in every vertex order
and retains the required uniform coordinate degree.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling

universe u v
variable {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]

theorem fixedClass_coordinateDensity_le_capacity_of_size_bound
    (F : ∀ i, KGraph 3 (C i)) {m : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ m) (hm : 3 ≤ m)
    (s : ℕ) (hs : 0 < s) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∀ B : Face 3 (Fin n) → Palette 3 (Fin s), ∀ d : ℝ,
        (ofConstituents B hs).CoordinateDense d → FreeFamily F (ofConstituents B hs) →
          d ≤ Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) := by
  obtain ⟨n₀, hn₀⟩ := ReducedConstituents.exists_homogeneous_threshold 3 m s
  refine ⟨n₀, ?_⟩
  intro n hn B d hB hfree
  obtain ⟨f, P, hP⟩ := hn₀ n hn B
  have hB' := (ofConstituents_coordinateDense_iff B hs d).mp hB
  obtain ⟨a, _, ha⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (Finset.univ : Finset (Fin m)).card by simpa only [Finset.card_univ,
      Fintype.card_fin] using hm)
  let e : Face 3 (Fin m) := ⟨a, ha⟩
  have hdeg : P.CoordinateDegreeAtLeast (uniformWeight (Fin s)) d := by
    simpa only [hP e] using hB' (Face.map f.toEmbedding e)
  let : NeZero s := ⟨hs.ne'⟩
  have hcap := Palette.CoordinateDegreeAtLeast.le_capacity_of_probabilityWeight P
    (by decide) isProbabilityWeight_uniformWeight hdeg
  exact hcap.trans (Palette.coordinateDegreeCapacity_le_deficientCoordinateCapacity
    (deficient_of_homogeneous_freeFamily F hsize B hs hfree f P hP))

/-- All sufficiently large free reduced graphs have minimum coordinate
degree at most the deficient coordinate capacity plus any positive error. -/
theorem eventually_coordinateDensity_le_capacity_of_size_bound
    (F : ∀ i, KGraph 3 (C i)) {q : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ (R : ReducedGraph 3 (Fin n)) (d : ℝ),
      R.CoordinateDense d → FreeFamily F R →
        d ≤ Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) + ε := by
  obtain ⟨s, hs, hcontract⟩ := exists_coordinate_contraction hε
  obtain ⟨m₀, hm₀⟩ := fixedClass_coordinateDensity_le_capacity_of_size_bound F
    (m := max 3 q) (fun i => (hsize i).trans (le_max_right _ _)) (le_max_left _ _) s hs
  obtain ⟨N₀, hN₀⟩ := hcontract (max 3 m₀) (le_max_left _ _)
  refine ⟨N₀, ?_⟩
  intro n hn R d hR hfree
  obtain ⟨f, S, hsample⟩ := hN₀ n hn R d hR
  have hsampleFree : FreeFamily F (ofConstituents
      (fun e => R.sampledConstituents S (Face.map f.toEmbedding e)) hs) :=
    (hfree.sampled S hs).restrictConstituents (R.sampledConstituents S) hs f
  have hsampleDense : (ofConstituents
      (fun e => R.sampledConstituents S (Face.map f.toEmbedding e)) hs).CoordinateDense
        (d - ε) := (ofConstituents_coordinateDense_iff _ hs _).mpr hsample
  have hbound := hm₀ (max 3 m₀) (le_max_right _ _)
    (fun e => R.sampledConstituents S (Face.map f.toEmbedding e)) (d - ε)
    hsampleDense hsampleFree
  linarith only [hbound]

theorem eventually_coordinateDensity_le_capacity [Fintype ι]
    (F : ∀ i, KGraph 3 (C i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ (R : ReducedGraph 3 (Fin n)) (d : ℝ),
      R.CoordinateDense d → FreeFamily F R →
        d ≤ Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) + ε :=
  eventually_coordinateDensity_le_capacity_of_size_bound F
    (q := Finset.univ.sup (fun i => Fintype.card (C i)))
    (fun i => Finset.le_sup (f := fun i => Fintype.card (C i)) (Finset.mem_univ i)) hε

theorem eventually_embeds_above_coordinateCapacity [Fintype ι]
    (F : ∀ i, KGraph 3 (C i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ R : ReducedGraph 3 (Fin n),
      R.CoordinateDense (Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) + ε) →
        ∃ i, Nonempty (Embedding (F i) R) := by
  obtain ⟨N₀, hN₀⟩ := eventually_coordinateDensity_le_capacity F (half_pos hε)
  refine ⟨N₀, ?_⟩
  intro n hn R hR
  by_contra h
  have hfree : FreeFamily F R := fun i hi => h ⟨i, hi⟩
  have hbound := hN₀ n hn R _ hR hfree
  linarith only [hbound, hε]

end SingletonTransfer.ReducedGraph
