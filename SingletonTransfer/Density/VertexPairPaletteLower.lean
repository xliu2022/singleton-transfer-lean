module

public import SingletonTransfer.Density.VertexPairConcentration
public import SingletonTransfer.Palette.CoordinateClassCapacity

/-!
# The genuine vertex–pair palette lower bound

Random pair coloring by a deficient palette yields actual forbidden-free
three-graphs satisfying all vertex–pair tests. The attained supported
coordinate-degree objective and then the unrestricted finite-palette
supremum therefore give lower bounds on the actual Turan parameter.
-/

@[expose] public section

namespace SingletonTransfer.VertexPairDensity

universe u v w
variable {ι : Type u} {V : ι → Type v} [∀ i, Fintype (V i)]

theorem coordinateDegree_realizable_of_deficient (F : ∀ i, KGraph 3 (V i))
    {C : Type w} [Fintype C] (P : Palette 3 C)
    (hP : Palette.Deficient (Palette.FaceFamily.palette F) P)
    {μ : C → ℝ} (hμ : Palette.IsProbabilityWeight μ) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : P.CoordinateDegreeAtLeast μ d) :
    realizable F d := by
  classical
  intro η hη N
  obtain ⟨n, hn, χ, hχ⟩ := Palette.exists_large_faceColour_vertexPairDense
    P hμ hd0 hd1 hd hη N
  exact ⟨n, hn, P.graphOfFaceColours χ, P.graphOfFaceColours_freeFamily F hP χ, hχ⟩

theorem coordinateDegree_le_density_of_deficient (F : ∀ i, KGraph 3 (V i))
    {C : Type w} [Fintype C] (P : Palette 3 C)
    (hP : Palette.Deficient (Palette.FaceFamily.palette F) P)
    {μ : C → ℝ} (hμ : Palette.IsProbabilityWeight μ) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : P.CoordinateDegreeAtLeast μ d) :
    d ≤ density F :=
  le_density ⟨hd0, hd1, coordinateDegree_realizable_of_deficient F P hP hμ hd0 hd1 hd⟩

theorem coordinateDegreeCapacity_le_density_of_deficient (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) {C : Type w} [Fintype C] (P : Palette 3 C)
    (hP : Palette.Deficient (Palette.FaceFamily.palette F) P) :
    Palette.coordinateDegreeCapacity P ≤ density F := by
  apply Palette.coordinateDegreeCapacity_le P (density_nonneg hF)
  intro z hz
  obtain ⟨hμ, hd, hdeg⟩ := (Palette.mem_coordinateDegreeFeasible_iff P z.1 z.2).mp hz
  exact coordinateDegree_le_density_of_deficient F P hP hμ hd.1 hd.2 hdeg

/-- The lower half of the vertex–pair palette characterization follows
from actual finite hypergraph constructions, without a characterization
or a reduced-extraction premise. -/
theorem deficientCoordinateCapacity_le_density (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) ≤ density F := by
  apply FinitePalette.coordinateDegreeCapacity_le (Palette.deficientModels_nonempty _
    (Palette.FaceFamily.palette_tuples_nonempty F hF))
  intro P hP
  exact coordinateDegreeCapacity_le_density_of_deficient F hF P.palette hP

end SingletonTransfer.VertexPairDensity
