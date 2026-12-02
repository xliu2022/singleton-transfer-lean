module

public import SingletonTransfer.Density.CherryReducedApproximation
public import SingletonTransfer.Density.CherryDirectedLower
public import SingletonTransfer.Cherry.RobustReducedCriterion

/-!
# The actual cherry density equals the directed face-palette density

The original-host hierarchy gives almost every completion line. Filling
the exceptional lines costs a controlled actual tensor mass, and the
uniform positive directed-seed margin recovers a copy in the unfilled
reduced graph. The original-host embedding theorem gives the contradiction.
Together with the reverse construction this closes the representation.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.CherryDensity

universe u v
variable {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem density_le_directed_face (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    density F ≤ DirectedDensity.density (Palette.FaceFamily.palette F) := by
  apply TestDensity.density_le hF
  intro d hd
  by_contra hle
  have hgap := lt_of_not_ge hle
  let a := DirectedDensity.density (Palette.FaceFamily.palette F)
  have ha0 : 0 ≤ a := DirectedDensity.density_nonneg (Palette.FaceFamily.palette_tuples_nonempty F hF)
  have hdpos : 0 < d := ha0.trans_lt hgap
  let ε := (d - a) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith only [hgap]
  have hD : a < d - ε := by dsimp only [ε]; linarith only [hgap]
  have hD1 : d - ε ≤ 1 := (sub_le_self _ hε.le).trans hd.2.1
  obtain ⟨α, hα, m, hm, hforce⟩ :=
    Cherry.exists_reduced_embedding_of_few_low_completions_faceFamily F hF hD1 hD
  obtain ⟨error, herror, N, happrox⟩ := nearCompletionReducedApproximation
    F hF hdpos hd.2.1 hε hα m hm
  obtain ⟨n, hn, G, hGfree, hGdense⟩ := hd.2.2 error herror N
  obtain ⟨M, hM, B, hB, hBfree⟩ := happrox n hn G hGfree hGdense
  obtain ⟨i, hi⟩ := hforce M hM B hB
  exact hBfree i hi

/-- The complete original-host cherry characterization, for arbitrary
finite forbidden families and all source vertex orders. -/
theorem density_eq_directed_face_density (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    density F = DirectedDensity.density (Palette.FaceFamily.palette F) :=
  le_antisymm (density_le_directed_face F hF) (directed_face_density_le F hF)

end SingletonTransfer.CherryDensity
