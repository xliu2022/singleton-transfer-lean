module

public import SingletonTransfer.Density.Test

/-!
# The complete-layer uniform Turán density

This is the manuscript's actual coordinate-test parameter for all
`(k-2)`-subsets of the `k` coordinate positions.
-/

@[expose] public section

namespace SingletonTransfer.UniformDensity

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

abbrev realizable (F : ∀ i, KGraph k (C i)) (d : ℝ) : Prop :=
  TestDensity.realizable F (TestSystem.completeLayer k) d

abbrev admissible (F : ∀ i, KGraph k (C i)) (d : ℝ) : Prop :=
  TestDensity.admissible F (TestSystem.completeLayer k) d

noncomputable def density (F : ∀ i, KGraph k (C i)) : ℝ :=
  TestDensity.density F (TestSystem.completeLayer k)

theorem density_nonneg {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : 0 ≤ density F :=
  TestDensity.density_nonneg hF _

theorem density_le_one {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : density F ≤ 1 :=
  TestDensity.density_le_one hF _

theorem density_le_ordinary {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : density F ≤ OrdinaryDensity.density F :=
  TestDensity.density_le_ordinary hF _

theorem le_density {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (hd : admissible F d) : d ≤ density F := TestDensity.le_density hd

theorem le_density_of_realizable_lt {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ d < a, realizable F d) : a ≤ density F :=
  TestDensity.le_density_of_realizable_lt hF ha h

theorem realizable_of_lt_density {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : d < density F) :
    realizable F d := TestDensity.realizable_of_lt_density hF hd

end SingletonTransfer.UniformDensity
