module

public import SingletonTransfer.Density.FaceConcentration
public import SingletonTransfer.Palette.ClassCapacity

/-!
# The palette lower bound for actual uniform Turán density

Independent colours on all ambient faces produce arbitrarily large
forbidden-free graphs satisfying every complete-layer coordinate test.
Taking first the weight supremum and then the finite-palette supremum gives
the lower half of the manuscript's uniform palette characterization.
-/

@[expose] public section

namespace SingletonTransfer.UniformDensity

universe u v w
variable {k : ℕ} {ι : Type u} {V : ι → Type v} [∀ i, Fintype (V i)]

/-- Every probability weighting of a deficient palette is realized by
arbitrarily large actual forbidden-free uniformly dense graphs. -/
theorem weightedValue_realizable_of_deficient (F : ∀ i, KGraph k (V i))
    (hk : 2 ≤ k) {C : Type w} [Fintype C] (P : Palette k C)
    (hP : Palette.Deficient (Palette.FaceFamily.palette F) P)
    {w : C → ℝ} (hw : Palette.IsProbabilityWeight w) :
    realizable F (Palette.weightedValue P w) := by
  classical
  intro ε hε N
  obtain ⟨n, hn, χ, hχ⟩ := Palette.exists_large_faceColour_testDense P hw hk hε N
  exact ⟨n, hn, P.graphOfFaceColours χ, P.graphOfFaceColours_freeFamily F hP χ, hχ⟩

theorem weightedValue_le_density_of_deficient (F : ∀ i, KGraph k (V i))
    (hk : 2 ≤ k) {C : Type w} [Fintype C] (P : Palette k C)
    (hP : Palette.Deficient (Palette.FaceFamily.palette F) P)
    {w : C → ℝ} (hw : Palette.IsProbabilityWeight w) :
    Palette.weightedValue P w ≤ density F :=
  le_density ⟨Palette.weightedValue_nonneg P hw.1, Palette.weightedValue_le_one P hw,
    weightedValue_realizable_of_deficient F hk P hP hw⟩

/-- The entire Lagrangian of each finite deficient palette is a lower bound. -/
theorem lagrangian_le_density_of_deficient (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 2 ≤ k)
    {C : Type w} [Fintype C] (P : Palette k C)
    (hP : Palette.Deficient (Palette.FaceFamily.palette F) P) :
    Palette.lagrangian P ≤ density F :=
  Palette.lagrangian_le P (density_nonneg hF)
    (fun _ hw => weightedValue_le_density_of_deficient F hk P hP hw)

/-- The lower half of the uniform palette interface, with density defined
through actual graph counts and with no characterization assumption. -/
theorem deficientCapacity_le_density (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 2 ≤ k) :
    Palette.deficientCapacity (Palette.FaceFamily.palette F) ≤ density F := by
  apply FinitePalette.capacity_le (Palette.deficientModels_nonempty _
    (Palette.FaceFamily.palette_tuples_nonempty F hF))
  intro P hP
  exact lagrangian_le_density_of_deficient F hF hk P.palette hP

end SingletonTransfer.UniformDensity
