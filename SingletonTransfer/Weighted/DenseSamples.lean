module

public import SingletonTransfer.Weighted.BoxMean
public import SingletonTransfer.Weighted.SetSections
public import SingletonTransfer.Weighted.EmpiricalSampling

/-!
# Dense finite samples and a frequent finite type

A mean surplus gives positive mass above a threshold. Removing a controlled
bad event preserves a strict surplus, and finite fibers supply a frequent
type. Uniform sample masses are converted exactly to cardinalities.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v

section FiniteMass

variable {X : Type u} [Fintype X]

/-- A function bounded above by one has mean at most the nonnegative
threshold plus the mass of its strict superlevel set. -/
theorem mean_le_add_mass_superlevel {μ g : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, g x ≤ 1) :
    mean μ g ≤ a + mass μ (Finset.univ.filter fun x => a < g x) := by
  classical
  let S := Finset.univ.filter fun x => a < g x
  have hpoint (x : X) : g x ≤ a + indicator S x := by
    by_cases hx : a < g x
    · have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      simp only [indicator, hmem, ite_true]
      linarith only [hg x, ha]
    · have hnot : x ∉ S := by simpa only [S, Finset.mem_filter, Finset.mem_univ,
          true_and] using hx
      simpa only [indicator, hnot, ite_false, add_zero] using le_of_not_gt hx
  calc
    mean μ g ≤ mean μ (fun x => a + indicator S x) := mean_mono hμ.1 hpoint
    _ = a + mass μ S := by rw [mean_add, mean_const hμ, mean_indicator]

/-- A bad event of mass at most `ε` can be discarded from a strict
`2*ε` mean surplus. -/
theorem mass_superlevel_outside_bad_gt {μ g : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) {a ε : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, g x ≤ 1) (B : Finset X)
    (hmean : a + 2 * ε < mean μ g) (hB : mass μ B ≤ ε) :
    ε < mass μ (Finset.univ.filter fun x => x ∉ B ∧ a < g x) := by
  classical
  let S := Finset.univ.filter fun x => a < g x
  let T := Finset.univ.filter fun x => x ∉ B ∧ a < g x
  have hsub : S ⊆ T ∪ B := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union.mpr (Or.inr hxB)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hxB, (Finset.mem_filter.mp hx).2⟩))
  have hsplit : mass μ S ≤ mass μ T + mass μ B :=
    (mass_mono hμ.1 hsub).trans (mass_union_le hμ.1 T B)
  have hbound := mean_le_add_mass_superlevel hμ ha hg
  change mean μ g ≤ a + mass μ S at hbound
  change ε < mass μ T
  linarith only [hmean, hB, hsplit, hbound]

variable {Y : Type v} [Fintype Y] [DecidableEq Y]

omit [Fintype X] in
/-- The finite fibers partition the mass of any finite set. -/
theorem sum_mass_fibers (μ : X → ℝ) (S : Finset X) (f : X → Y) :
    (∑ y, mass μ (S.filter fun x => f x = y)) = mass μ S := by
  classical
  simp only [mass, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

omit [Fintype X] in
/-- Some finite type receives more than its average share of a strict
mass surplus. -/
theorem exists_fiber_mass_gt [Nonempty Y] (μ : X → ℝ) (S : Finset X)
    (f : X → Y) {r : ℝ} (h : r < mass μ S) :
    ∃ y, r / (Fintype.card Y : ℝ) < mass μ (S.filter fun x => f x = y) := by
  classical
  by_contra! hnone
  have hle := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset Y)) => hnone y)
  rw [sum_mass_fibers] at hle
  have hc : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ _y : Y, r / (Fintype.card Y : ℝ)) = r := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hsum] at hle
  exact (not_lt_of_ge hle) h

end FiniteMass

/-- Under iid uniform sampling every function has the same mass. -/
theorem mass_uniform_samples (m n : ℕ) (S : Finset (Fin m → Fin n)) :
    mass (piWeight (fun _ : Fin m => uniformFinWeight n)) S =
      (S.card : ℝ) / (n : ℝ) ^ m := by
  simp only [mass, piWeight, uniformFinWeight, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul,
    div_pow, one_pow, mul_one_div]

/-- The bad event of a repeated sampled vertex has the sharp birthday bound. -/
theorem mass_noninjective_uniform_samples_le (m n : ℕ) (hn : 0 < n) :
    mass (piWeight (fun _ : Fin m => uniformFinWeight n))
      (Finset.univ.filter fun x : Fin m → Fin n => ¬ Function.Injective x) ≤
      (m.choose 2 : ℝ) / (n : ℝ) := by
  classical
  have hcompl : (Finset.univ.filter fun x : Fin m → Fin n => ¬ Function.Injective x) =
      (Finset.univ.filter (Function.Injective : (Fin m → Fin n) → Prop))ᶜ := by
    ext x
    simp
  rw [hcompl, mass_compl_eq_one_sub
    (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformFinWeight hn)),
    mass_uniform_samples, card_injective_position_maps]
  have hbound := one_sub_choose_div_le_descFactorial_div_pow hn m
  linarith only [hbound]

end SingletonTransfer.WeightedKernel
