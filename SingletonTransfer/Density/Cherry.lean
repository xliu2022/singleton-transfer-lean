module

public import SingletonTransfer.Density.Test

/-! Cherry density uses two ordered-pair tests with one common coordinate. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.CherryDensity

universe u v
variable {ι : Type u} {C : ι → Type v}

def tests : TestSystem 3 := {{0,1},{0,2}}

abbrev realizable (F : ∀ i, KGraph 3 (C i)) (d : ℝ) : Prop := TestDensity.realizable F tests d
abbrev admissible (F : ∀ i, KGraph 3 (C i)) (d : ℝ) : Prop := TestDensity.admissible F tests d
noncomputable def density (F : ∀ i, KGraph 3 (C i)) : ℝ := TestDensity.density F tests

theorem density_nonneg {F : ∀ i, KGraph 3 (C i)} (hF : ∀ i, (F i).edges.Nonempty) :
    0 ≤ density F := TestDensity.density_nonneg hF tests

theorem density_le_one {F : ∀ i, KGraph 3 (C i)} (hF : ∀ i, (F i).edges.Nonempty) :
    density F ≤ 1 := TestDensity.density_le_one hF tests

theorem le_density {F : ∀ i, KGraph 3 (C i)} {d : ℝ} (hd : admissible F d) :
    d ≤ density F := TestDensity.le_density hd

end SingletonTransfer.CherryDensity
