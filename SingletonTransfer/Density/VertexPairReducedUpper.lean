module

public import SingletonTransfer.Density.VertexPairPaletteLower
public import SingletonTransfer.Reduced.CoordinateCapacity

/-!
# The actual reduced approximation interface for vertex–pair density

The finite reduced coordinate-capacity theorem turns an actual
minimum-degree reduced approximation into the upper half of the palette
characterization. The host construction is discharged separately.
-/

@[expose] public section

namespace SingletonTransfer.VertexPairDensity

universe u v
variable {ι : Type u} {C : ι → Type v} [Fintype ι] [∀ i, Fintype (C i)]

def ReducedApproximation (F : ∀ i, KGraph 3 (C i)) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : KGraph 3 (Fin n), KGraph.FreeFamily F G → G.TestDense tests d η →
        ∃ r : ℕ, m ≤ r ∧ ∃ R : ReducedGraph 3 (Fin r),
          R.CoordinateDense (d - ε) ∧ ReducedGraph.FreeFamily F R

theorem realizable_le_deficientCoordinateCapacity_of_reducedApproximation
    (F : ∀ i, KGraph 3 (C i)) (happrox : ReducedApproximation F) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : realizable F d) :
    d ≤ Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, hm⟩ := ReducedGraph.eventually_coordinateDensity_le_capacity F (half_pos hε)
  obtain ⟨η, hη, N, hN⟩ := happrox d hd0 hd1 (ε / 2) (half_pos hε) m
  obtain ⟨n, hn, G, hfree, hG⟩ := hd η hη N
  obtain ⟨r, hr, R, hR, hRfree⟩ := hN n hn G hfree hG
  have h := hm r hr R (d - ε / 2) hR hRfree
  linarith only [h]

theorem density_le_deficientCoordinateCapacity_of_reducedApproximation
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (happrox : ReducedApproximation F) :
    density F ≤ Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) := by
  apply TestDensity.density_le hF
  intro d hd
  exact realizable_le_deficientCoordinateCapacity_of_reducedApproximation F happrox
    hd.1 hd.2.1 hd.2.2

theorem density_eq_deficientCoordinateCapacity_of_reducedApproximation
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (happrox : ReducedApproximation F) :
    density F = Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) :=
  le_antisymm (density_le_deficientCoordinateCapacity_of_reducedApproximation F hF happrox)
    (deficientCoordinateCapacity_le_density F hF)

end SingletonTransfer.VertexPairDensity
