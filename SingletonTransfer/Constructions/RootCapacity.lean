module

public import SingletonTransfer.Constructions.RootExpansion
public import SingletonTransfer.Palette.Lagrangian
public import SingletonTransfer.Transforms.Phi

/-!
# Exact Lagrangian of a root extension

The upper bound balances the root weights and normalizes the data weights.
For equality, assign equal mass to every root and rescale an optimal data
weighting. Thus Φ computes the capacity of the actual finite construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {k q : ℕ} {V : Type u}

/-- Equal root weights give the Bernstein polynomial exactly. -/
theorem rootPolynomial_uniform (q k : ℕ) (s : ℝ) :
    rootPolynomial q k (1 - s) (fun _ => s / (q : ℝ)) = bernstein q k s := by
  rw [rootPolynomial_eq_sum]
  unfold bernstein
  apply Finset.sum_congr rfl
  intro j hj
  rw [distinctMass_const, div_pow]
  ring

/-- Maclaurin balancing bounds the actual root polynomial by its value at
 equal root weights of the same total mass. -/
theorem rootPolynomial_le_bernstein (q k : ℕ) (hq : 0 < q) (b : Fin q → ℝ)
    (hb : ∀ r, 0 ≤ b r) {s : ℝ} (hbs : ∑ r, b r = s) (hs : s ≤ 1) :
    rootPolynomial q k (1 - s) b ≤ bernstein q k s := by
  rw [rootPolynomial_eq_sum]
  unfold bernstein
  apply Finset.sum_le_sum
  intro j hj
  have hd := distinctMass_le_uniform q j hq b hb
  rw [hbs] at hd
  calc
    _ ≤ (Nat.choose k j : ℝ) *
        ((Nat.descFactorial q j : ℝ) * (s / (q : ℝ)) ^ j) * (1 - s) ^ (k - j) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
        (pow_nonneg (sub_nonneg.mpr hs) _)
    _ = _ := by rw [div_pow]; ring

section Finite
variable [Fintype V]

/-- Every weighting of the root extension satisfies the scalar upper bound. -/
theorem weightedValue_rootExtension_le_phi (P : Palette k V) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) {w : V ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) :
    weightedValue (P.rootExtension q) w ≤ phi q k (lagrangian P) := by
  let s : ℝ := ∑ r : Fin q, w (Sum.inr r)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun r _ => hw.1 (Sum.inr r)
  have hd0 : 0 ≤ ∑ v : V, w (Sum.inl v) :=
    Finset.sum_nonneg fun v _ => hw.1 (Sum.inl v)
  have htotal : (∑ v : V, w (Sum.inl v)) + s = 1 := by
    simpa only [Fintype.sum_sum_type] using hw.2
  have hs1 : s ≤ 1 := by linarith
  have hd : (∑ v : V, w (Sum.inl v)) = 1 - s := by linarith
  have hroot := rootPolynomial_le_bernstein q k hq (w ∘ Sum.inr)
    (fun r => hw.1 (Sum.inr r)) (s := s) rfl hs1
  have hdata := weightedValue_le_lagrangian_mul_mass_pow P hk
    (fun v => hw.1 (Sum.inl v))
  change weightedValue P (w ∘ Sum.inl) ≤
    lagrangian P * (∑ v : V, w (Sum.inl v)) ^ k at hdata
  rw [hd] at hdata
  calc
    weightedValue (P.rootExtension q) w =
        rootPolynomial q k (1 - s) (w ∘ Sum.inr) - (1 - s) ^ k +
          weightedValue P (w ∘ Sum.inl) := by
      rw [weightedValue_rootExtension_eq, hd]
    _ ≤ bernstein q k s - (1 - s) ^ k + lagrangian P * (1 - s) ^ k := by
      linarith
    _ = phiObjective q k (lagrangian P) s := by unfold phiObjective; ring
    _ ≤ phi q k (lagrangian P) := phiObjective_le_phi q k _ ⟨hs0, hs1⟩

/-- Scale the data weighting to mass 1-s and give each root mass s/q. -/
def rootWeight (q : ℕ) (s : ℝ) (w : V → ℝ) : V ⊕ Fin q → ℝ :=
  Sum.elim (fun v => (1 - s) * w v) (fun _ => s / (q : ℝ))

theorem isProbabilityWeight_rootWeight (q : ℕ) (hq : 0 < q) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {w : V → ℝ} (hw : IsProbabilityWeight w) :
    IsProbabilityWeight (rootWeight q s w) := by
  constructor
  · intro v
    cases v with
    | inl v => exact mul_nonneg (sub_nonneg.mpr hs.2) (hw.1 v)
    | inr r => exact div_nonneg hs.1 (Nat.cast_nonneg q)
  · rw [Fintype.sum_sum_type]
    simp only [rootWeight, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, hw.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    field_simp
    ring

/-- At the constructed weighting, the root-extension value is exactly the
 scalar objective for the original data value. -/
theorem weightedValue_rootExtension_rootWeight (P : Palette k V) (q : ℕ) (s : ℝ)
    {w : V → ℝ} (hw : IsProbabilityWeight w) :
    weightedValue (P.rootExtension q) (rootWeight q s w) =
      phiObjective q k (weightedValue P w) s := by
  rw [weightedValue_rootExtension_eq]
  have hd : (∑ v : V, rootWeight q s w (Sum.inl v)) = 1 - s := by
    simp only [rootWeight, Sum.elim_inl]
    rw [← Finset.mul_sum, hw.2, mul_one]
  rw [hd]
  change rootPolynomial q k (1 - s) (fun _ => s / (q : ℝ)) - (1 - s) ^ k +
    weightedValue P (fun v => (1 - s) * w v) = _
  rw [rootPolynomial_uniform, weightedValue_smul]
  unfold phiObjective
  ring

/-- Φ is the exact Lagrangian of the finite palette root extension. -/
theorem lagrangian_rootExtension_eq_phi [Nonempty V] (P : Palette k V) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) :
    lagrangian (P.rootExtension q) = phi q k (lagrangian P) := by
  apply le_antisymm
  · exact lagrangian_le (P.rootExtension q) (phi_nonneg q k (lagrangian_nonneg P))
      (fun w hw => weightedValue_rootExtension_le_phi P q hq hk hw)
  · obtain ⟨w, hw, hmax⟩ := exists_weightedValue_eq_lagrangian P
    apply phi_le
    intro s hs
    have hv := weightedValue_le_lagrangian (P.rootExtension q)
      (isProbabilityWeight_rootWeight q hq hs hw)
    rw [weightedValue_rootExtension_rootWeight P q s hw, hmax] at hv
    exact hv

/-- A data density bound transfers to the root extension without any
 structural assumptions on the palette. -/
theorem lagrangian_rootExtension_le_phi (P : Palette k V) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) {a : ℝ} (ha : lagrangian P ≤ a) :
    lagrangian (P.rootExtension q) ≤ phi q k a := by
  apply lagrangian_le _ (phi_nonneg q k ((lagrangian_nonneg P).trans ha))
  intro w hw
  exact (weightedValue_rootExtension_le_phi P q hq hk hw).trans (phi_mono q k ha)


/-- Keeping only injective tuples gives the same scalar upper bound for the
ordinary hypergraph root extension. -/
theorem lagrangian_simpleRootExtension_le_phi (P : Palette k V) (q : ℕ)
    (hq : 0 < q) (hk : 0 < k) :
    lagrangian (P.simpleRootExtension q) ≤ phi q k (lagrangian P) := by
  classical
  apply lagrangian_le _ (phi_nonneg q k (lagrangian_nonneg P))
  intro w hw
  exact (weightedValue_mono (Finset.filter_subset _ _) hw.1).trans
    (weightedValue_rootExtension_le_phi P q hq hk hw)

/-- Root extension preserves the property of having Lagrangian below one. -/
theorem lagrangian_rootExtension_lt_one (P : Palette k V) (q : ℕ)
    (hq : 0 < q) (hk : 2 ≤ k) (hP : lagrangian P < 1) :
    lagrangian (P.rootExtension q) < 1 := by
  exact (lagrangian_rootExtension_le_phi P q hq (by omega) le_rfl).trans_lt
    (phi_lt_one q k hq hk hP)

/-- Any palette mapping to a root extension satisfies its capacity bound. -/
theorem Hom.lagrangian_le_phi_rootExtension {U : Type*} [Fintype U]
    {Q : Palette k U} {P : Palette k V} (q : ℕ) (hq : 0 < q) (hk : 0 < k)
    (f : Hom Q (P.rootExtension q)) {a : ℝ} (ha : lagrangian P ≤ a) :
    lagrangian Q ≤ phi q k a :=
  f.lagrangian_le.trans (lagrangian_rootExtension_le_phi P q hq hk ha)

end Finite
end SingletonTransfer.Palette
