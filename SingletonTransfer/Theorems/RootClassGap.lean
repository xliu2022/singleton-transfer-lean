module

public import SingletonTransfer.Theorems.RootClassCapacity
public import SingletonTransfer.Palette.ForbiddenGap

/-!
# Strict capacity bounds for the root-deletion classes

One finite rainbow forbidden member gives a uniform gap for the data class.
The proved root-capacity identity and the strict scalar bound for Φ then give
the strict bound for the whole root class.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {ι : Type u} {W : ι → Type v}

/-- The full root-deletion class has capacity strictly below one. -/
theorem rootClassCapacity_lt_one (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hq : 0 < q) (hk : 2 ≤ k) (hA : ∀ i, (A i).tuples.Nonempty)
    (i : ι) [Fintype (W i)] (hR : (A i).Rainbow) :
    rootClassCapacity A q < 1 := by
  rw [rootClassCapacity_eq_phi A q hq (by omega) hA]
  exact phi_lt_one q k hq hk (deficientCapacity_lt_one A hA i hR)

/-- The symmetric rainbow root-deletion class has capacity strictly below one. -/
theorem ordinaryRootClassCapacity_lt_one (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hq : 0 < q) (hk : 2 ≤ k) (hA : ∀ i, (A i).tuples.Nonempty)
    (i : ι) [Fintype (W i)] (hR : (A i).Rainbow) :
    ordinaryRootClassCapacity A q < 1 := by
  rw [ordinaryRootClassCapacity_eq_phi A q hq (by omega) hA]
  exact phi_lt_one q k hq hk (ordinaryDeficientCapacity_lt_one A hA i hR)

end SingletonTransfer.Palette
