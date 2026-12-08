module

public import SingletonTransfer.Density.OrdinaryUpper

/-! # The exact Lagrangian supremum in Lemma 2.2 -/

@[expose] public section

namespace SingletonTransfer.Structure

open KGraph Palette

universe u v

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Lagrangians of actual finite hom-free hypergraphs, with the factor `k!`
included.  The empty graph and zero-order graph are permitted. -/
def homFreeLagrangians (F : ∀ i, KGraph k (C i)) : Set ℝ :=
  {a | ∃ n : ℕ, ∃ G : KGraph k (Fin n),
    HomFreeFamily F G ∧ lagrangian G.toPalette = a}

omit [Fintype ι] in
theorem homFreeLagrangians_eq_palette_values (F : ∀ i, KGraph k (C i)) :
    homFreeLagrangians F = FinitePalette.values
      (fun P => Deficient (fun i => (F i).toPalette) P.palette ∧
        P.palette.Rainbow ∧ P.palette.Symmetric) := by
  classical
  ext a
  constructor
  · rintro ⟨n, G, hG, ha⟩
    exact ⟨⟨n, G.toPalette⟩,
      ⟨(homFreeFamily_iff_deficient F G).mp hG, G.toPalette_rainbow,
        G.toPalette_symmetric⟩, ha⟩
  · rintro ⟨P, hP, ha⟩
    let G := P.palette.toKGraph hP.2.1
    have he : G.toPalette = P.palette := toKGraph_toPalette hP.2.1 hP.2.2
    refine ⟨P.order, G, ?_, ?_⟩
    · apply (homFreeFamily_iff_deficient F G).mpr
      simpa only [he] using hP.1
    · simpa only [he] using ha

/-- The capacity identity is the supremum over the graphs in the manuscript's
class `D`, with no external upper bound or removal premise. -/
theorem density_eq_sSup_homFreeLagrangians (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    OrdinaryDensity.density F = sSup (homFreeLagrangians F) := by
  rw [homFreeLagrangians_eq_palette_values]
  exact OrdinaryDensity.density_eq_ordinaryDeficientCapacity F hF

end SingletonTransfer.Structure
