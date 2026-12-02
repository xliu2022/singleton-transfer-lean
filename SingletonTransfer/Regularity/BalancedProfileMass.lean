module

public import SingletonTransfer.Regularity.Relative
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Balanced actual profile fibers and density loss

A profile map partitions the ambient finite set into its actual fibers.
Lower fiber sizes convert exceptional vertex mass into an unweighted
profile fraction. Upper fiber sizes bound the loss when only regular
profiles of sufficient edge density are retained.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ProfileMass

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {P : Type v} [Fintype P]

/-- The actual elements of the ambient set with profile `p`. -/
def fiber (f : X → P) (Ω : Finset X) (p : P) : Finset X :=
  Ω.filter fun x => f x = p

/-- The actual elements whose profiles belong to the specified label set. -/
def preimage (f : X → P) (Ω : Finset X) (B : Finset P) : Finset X :=
  Ω.filter fun x => f x ∈ B

/-- Uniform fraction of the full finite profile type. -/
def fraction (B : Finset P) : ℝ := B.card / (Fintype.card P : ℝ)

omit [Fintype P] in
@[simp] theorem mem_fiber (f : X → P) (Ω : Finset X) (p : P) (x : X) :
    x ∈ fiber f Ω p ↔ x ∈ Ω ∧ f x = p := by
  simp only [fiber, Finset.mem_filter]

omit [Fintype P] in
@[simp] theorem mem_preimage (f : X → P) (Ω : Finset X) (B : Finset P) (x : X) :
    x ∈ preimage f Ω B ↔ x ∈ Ω ∧ f x ∈ B := by
  simp only [preimage, Finset.mem_filter]

omit [Fintype P] in
theorem fiber_mono (f : X → P) {E Ω : Finset X} (hE : E ⊆ Ω) (p : P) :
    fiber f E p ⊆ fiber f Ω p := by
  intro x hx
  exact (mem_fiber f Ω p x).mpr ⟨hE ((mem_fiber f E p x).mp hx).1,
    ((mem_fiber f E p x).mp hx).2⟩

/-- No covering or enumerating hypothesis is needed: the fibers count
every actual ambient element once. -/
theorem sum_card_fiber (f : X → P) (Ω : Finset X) :
    ∑ p : P, (fiber f Ω p).card = Ω.card := by
  simpa only [fiber, Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter Ω Finset.univ f

theorem sum_cast_card_fiber (f : X → P) (Ω : Finset X) :
    ∑ p : P, ((fiber f Ω p).card : ℝ) = Ω.card := by
  exact_mod_cast sum_card_fiber f Ω

omit [Fintype P] in
theorem sum_card_fiber_over (f : X → P) (Ω : Finset X) (B : Finset P) :
    ∑ p ∈ B, (fiber f Ω p).card = (preimage f Ω B).card :=
  Finset.sum_card_fiberwise_eq_card_filter Ω B f

omit [Fintype P] in
theorem sum_cast_card_fiber_over (f : X → P) (Ω : Finset X) (B : Finset P) :
    ∑ p ∈ B, ((fiber f Ω p).card : ℝ) = (preimage f Ω B).card := by
  exact_mod_cast sum_card_fiber_over f Ω B

theorem fraction_nonneg (B : Finset P) : 0 ≤ fraction B :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fraction_le_one (B : Finset P) : fraction B ≤ 1 := by
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_le_univ B
  · exact Nat.cast_nonneg _

omit [Fintype P] in
theorem card_preimage_le_of_upper (f : X → P) (Ω : Finset X) (B : Finset P)
    {U : ℝ} (hupper : ∀ p, ((fiber f Ω p).card : ℝ) ≤ U) :
    ((preimage f Ω B).card : ℝ) ≤ B.card * U := by
  rw [← sum_cast_card_fiber_over]
  calc
    _ ≤ ∑ _p ∈ B, U := Finset.sum_le_sum fun p _ => hupper p
    _ = _ := by simp

/-- Minimum actual fiber size converts bad mass into a fraction of all
profiles. The denominator is positive because `σ < 1` and `Ω` is nonempty. -/
theorem fraction_le_mass_of_lower (f : X → P) (Ω : Finset X) (B : Finset P)
    {σ : ℝ} (hΩ : Ω.Nonempty) (hσ : σ < 1)
    (hlower : ∀ p, (1 - σ) * (Ω.card : ℝ) / Fintype.card P ≤
      (fiber f Ω p).card) :
    fraction B ≤ (preimage f Ω B).card / ((1 - σ) * (Ω.card : ℝ)) := by
  have hN : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr hσ) hN)).mpr
  calc
    _ = ∑ _p ∈ B, (1 - σ) * (Ω.card : ℝ) / Fintype.card P := by
      simp only [fraction, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ p ∈ B, ((fiber f Ω p).card : ℝ) :=
      Finset.sum_le_sum fun p _ => hlower p
    _ = _ := sum_cast_card_fiber_over f Ω B

/-- A normalized exceptional-mass budget loses only the lower balance factor. -/
theorem fraction_le_of_mass_bound (f : X → P) (Ω : Finset X) (B : Finset P)
    {σ η : ℝ} (hΩ : Ω.Nonempty) (hσ : σ < 1)
    (hlower : ∀ p, (1 - σ) * (Ω.card : ℝ) / Fintype.card P ≤
      (fiber f Ω p).card)
    (hmass : ((preimage f Ω B).card : ℝ) ≤ η * Ω.card) :
    fraction B ≤ η / (1 - σ) := by
  have hN : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  calc
    _ ≤ (preimage f Ω B).card / ((1 - σ) * (Ω.card : ℝ)) :=
      fraction_le_mass_of_lower f Ω B hΩ hσ hlower
    _ ≤ (η * Ω.card) / ((1 - σ) * (Ω.card : ℝ)) :=
      div_le_div_of_nonneg_right hmass (mul_nonneg (sub_pos.mpr hσ).le hN.le)
    _ = _ := by field_simp

/-- Regular labels whose actual edge density is at least the threshold. -/
def retainedProfiles (f : X → P) (Ω E : Finset X) (regular : P → Prop)
    (τ : ℝ) : Finset P :=
  Finset.univ.filter fun p => regular p ∧
    τ * ((fiber f Ω p).card : ℝ) ≤ (fiber f E p).card

@[simp] theorem mem_retainedProfiles (f : X → P) (Ω E : Finset X)
    (regular : P → Prop) (τ : ℝ) (p : P) :
    p ∈ retainedProfiles f Ω E regular τ ↔ regular p ∧
      τ * ((fiber f Ω p).card : ℝ) ≤ (fiber f E p).card := by
  simp only [retainedProfiles, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Retained cells, low-density cells, and bad cells bound the actual edge
count. This form allows any supplied sets of retained and bad labels. -/
theorem card_le_retained_and_bad (f : X → P) {Ω E : Finset X}
    (hE : E ⊆ Ω) (A B : Finset P) {τ U : ℝ} (hτ : 0 ≤ τ)
    (hupper : ∀ p, ((fiber f Ω p).card : ℝ) ≤ U)
    (hlow : ∀ p, p ∉ A → p ∉ B →
      ((fiber f E p).card : ℝ) ≤ τ * (fiber f Ω p).card) :
    (E.card : ℝ) ≤ U * A.card + τ * Ω.card + (preimage f Ω B).card := by
  have hpoint (p : P) : ((fiber f E p).card : ℝ) ≤
      (if p ∈ A then U else 0) + τ * (fiber f Ω p).card +
        (if p ∈ B then ((fiber f Ω p).card : ℝ) else 0) := by
    have he : ((fiber f E p).card : ℝ) ≤ (fiber f Ω p).card := by
      exact_mod_cast Finset.card_le_card (fiber_mono f hE p)
    have hτp : 0 ≤ τ * (fiber f Ω p).card := mul_nonneg hτ (Nat.cast_nonneg _)
    have hbp : 0 ≤ if p ∈ B then ((fiber f Ω p).card : ℝ) else 0 := by
      split_ifs <;> positivity
    by_cases hpA : p ∈ A
    · simp only [hpA, ite_true]
      linarith [he.trans (hupper p)]
    · by_cases hpB : p ∈ B
      · simp only [hpA, hpB, ite_false, ite_true, zero_add]
        linarith
      · simpa only [hpA, hpB, ite_false, zero_add, add_zero] using hlow p hpA hpB
  have hs := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset P)) => hpoint p
  have hA : (∑ p : P, if p ∈ A then U else 0) = U * A.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  have hB : (∑ p : P, if p ∈ B then ((fiber f Ω p).card : ℝ) else 0) =
      (preimage f Ω B).card := by
    simpa only [Finset.sum_ite_mem, Finset.univ_inter] using sum_cast_card_fiber_over f Ω B
  simpa only [Finset.sum_add_distrib, hA, hB, ← Finset.mul_sum,
    sum_cast_card_fiber] using hs

/-- Balanced upper fiber sizes give the density loss before absorbing the
factor multiplying the retained fraction. -/
theorem density_le_fractions (f : X → P) {Ω E : Finset X}
    (hΩ : Ω.Nonempty) (hE : E ⊆ Ω) (A B : Finset P) {σ τ : ℝ}
    (hτ : 0 ≤ τ)
    (hupper : ∀ p, ((fiber f Ω p).card : ℝ) ≤
      (1 + σ) * (Ω.card : ℝ) / Fintype.card P)
    (hlow : ∀ p, p ∉ A → p ∉ B →
      ((fiber f E p).card : ℝ) ≤ τ * (fiber f Ω p).card) :
    (E.card : ℝ) / Ω.card ≤
      (1 + σ) * fraction A + τ + (1 + σ) * fraction B := by
  have hN : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  apply (div_le_iff₀ hN).mpr
  have h := card_le_retained_and_bad f hE A B hτ hupper hlow
  have hb := card_preimage_le_of_upper f Ω B hupper
  calc
    _ ≤ (1 + σ) * (Ω.card : ℝ) / Fintype.card P * A.card +
        τ * Ω.card + B.card * ((1 + σ) * (Ω.card : ℝ) / Fintype.card P) := by
      linarith
    _ = _ := by unfold fraction; ring

/-- The manuscript's loss bound: `D ≤ a + σ + τ + (1+σ)b`. -/
theorem density_le_retained_fraction (f : X → P) {Ω E : Finset X}
    (hΩ : Ω.Nonempty) (hE : E ⊆ Ω) (regular : P → Prop) {σ τ : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hupper : ∀ p, ((fiber f Ω p).card : ℝ) ≤
      (1 + σ) * (Ω.card : ℝ) / Fintype.card P) :
    (E.card : ℝ) / Ω.card ≤ fraction (retainedProfiles f Ω E regular τ) +
      σ + τ + (1 + σ) * fraction (Finset.univ.filter fun p => ¬ regular p) := by
  have h := density_le_fractions f hΩ hE (retainedProfiles f Ω E regular τ)
    (Finset.univ.filter fun p => ¬ regular p) hτ hupper (by
      intro p hpA hpB
      have hr : regular p := by simpa using hpB
      have hsmall : ¬ τ * ((fiber f Ω p).card : ℝ) ≤ (fiber f E p).card :=
        fun hh => hpA ((mem_retainedProfiles f Ω E regular τ p).mpr ⟨hr, hh⟩)
      exact (lt_of_not_ge hsmall).le)
  have hσa := mul_le_mul_of_nonneg_left
    (fraction_le_one (retainedProfiles f Ω E regular τ)) hσ
  nlinarith only [h, hσa]

end SingletonTransfer.Regularity.ProfileMass
