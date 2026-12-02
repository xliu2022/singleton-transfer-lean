module

public import SingletonTransfer.Density.UniformPaletteLower
public import SingletonTransfer.Reduced.Capacity

/-!
# The final density interface for an actual reduced approximation

The remaining geometric statement is recorded with its full order of
quantifiers: every requested reduced size is fixed before the host error
and order cutoff, and the output is an actual dense forbidden-free reduced
graph. The already proved reduced capacity theorem then closes the density
upper bound. This file does not assert the geometric approximation itself.
-/

@[expose] public section

namespace SingletonTransfer.UniformDensity

universe u v

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)]

/-- The exact finite host-to-reduced statement sufficient for the uniform
density upper bound. Its construction is a separate geometric theorem. -/
def ReducedApproximation (F : ∀ i, KGraph k (C i)) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : KGraph k (Fin n), KGraph.FreeFamily F G →
        G.TestDense (TestSystem.completeLayer k) d η →
          ∃ r : ℕ, m ≤ r ∧ ∃ R : ReducedGraph k (Fin r),
            R.UniformDense (d - ε) ∧ ReducedGraph.FreeFamily F R

/-- An actual reduced approximation bounds every realizable density by
the palette capacity. Only the finite reduced capacity theorem is used. -/
theorem realizable_le_deficientCapacity_of_reducedApproximation
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (happrox : ReducedApproximation F) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : realizable F d) :
    d ≤ Palette.deficientCapacity (Palette.FaceFamily.palette F) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, hm⟩ := ReducedGraph.eventually_density_le_capacity F hk (half_pos hε)
  obtain ⟨η, hη, N, hN⟩ := happrox d hd0 hd1 (ε / 2) (half_pos hε) m
  obtain ⟨n, hn, G, hfree, hG⟩ := hd η hη N
  obtain ⟨r, hr, R, hR, hRfree⟩ := hN n hn G hfree hG
  have h := hm r hr R (d - ε / 2) hR hRfree
  linarith

/-- The finite approximation interface supplies the full missing upper
inequality for the actual coordinate-test density. -/
theorem density_le_deficientCapacity_of_reducedApproximation
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (happrox : ReducedApproximation F) :
    density F ≤ Palette.deficientCapacity (Palette.FaceFamily.palette F) := by
  apply TestDensity.density_le hF
  intro d hd
  exact realizable_le_deficientCapacity_of_reducedApproximation F hk happrox
    hd.1 hd.2.1 hd.2.2

/-- Conditional only on the displayed actual geometric approximation,
the palette characterization follows using the unconditional lower bound. -/
theorem density_eq_deficientCapacity_of_reducedApproximation
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (happrox : ReducedApproximation F) :
    density F = Palette.deficientCapacity (Palette.FaceFamily.palette F) :=
  le_antisymm (density_le_deficientCapacity_of_reducedApproximation F hF hk happrox)
    (deficientCapacity_le_density F hF (by omega))

/-- A strict capacity surplus forces an actual forbidden embedding once
the actual reduced approximation interface is supplied. -/
theorem eventually_embeds_above_capacity_of_reducedApproximation
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (happrox : ReducedApproximation F) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hd : Palette.deficientCapacity (Palette.FaceFamily.palette F) < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : KGraph k (Fin n), G.TestDense (TestSystem.completeLayer k) d η →
        ∃ i, Nonempty (KGraph.Embedding (F i) G) := by
  apply TestDensity.eventually_embeds hd0 hd1
  change density F < d
  rw [density_eq_deficientCapacity_of_reducedApproximation F hF hk happrox]
  exact hd

end SingletonTransfer.UniformDensity
