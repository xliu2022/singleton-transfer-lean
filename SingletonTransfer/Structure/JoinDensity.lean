module

public import SingletonTransfer.Structure.JoinPalette

/-!
# The density of a finite canonical join

The full root polynomial counts tuples sampled with replacement.  The
finite graph is obtained by discarding collisions, of total probability
at most `choose(r,2)/N`.  Equal-size root classes therefore give the scalar
objective from the paper with an explicit, vanishing error.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators

universe u v
variable {k q : ℕ} {D : Type u} {R : Fin q → Type v}
  [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

omit [∀ i, DecidableEq (R i)] in
theorem pushWeight_joinCollapse_uniform :
    Palette.pushWeight (joinCollapse : JoinVertex D R → D ⊕ Fin q)
      (fun _ => 1 / (Fintype.card (JoinVertex D R) : ℝ)) =
    Sum.elim (fun _ => 1 / (Fintype.card (JoinVertex D R) : ℝ))
      (fun i => (Fintype.card (R i) : ℝ) / Fintype.card (JoinVertex D R)) := by
  classical
  funext x
  unfold Palette.pushWeight
  simp only [Finset.sum_filter]
  cases x with
  | inl d =>
    rw [Fintype.sum_sum_type]
    simp [joinCollapse]
  | inr i =>
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [joinCollapse, div_eq_mul_inv]

theorem uniformValue_canonicalJoin_bounds [Nonempty D] (B : KGraph k D) :
    let ν := Sum.elim (fun _ : D => 1 / (Fintype.card (JoinVertex D R) : ℝ))
      (fun i => (Fintype.card (R i) : ℝ) / Fintype.card (JoinVertex D R))
    Palette.weightedValue (B.toPalette.rootExtension q) ν -
        (k.choose 2 : ℝ) / Fintype.card (JoinVertex D R) ≤ (canonicalJoin B R).uniformValue ∧
    (canonicalJoin B R).uniformValue ≤ Palette.weightedValue (B.toPalette.rootExtension q) ν := by
  dsimp only
  let P := (B.toPalette.rootExtension q).clone (joinCollapse : JoinVertex D R → D ⊕ Fin q)
  let μ : JoinVertex D R → ℝ := fun _ => 1 / Fintype.card (JoinVertex D R)
  have hμ : Palette.IsProbabilityWeight μ := by
    constructor
    · intro x
      positivity
    · simp only [μ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))
  have hv : Palette.weightedValue P μ =
      Palette.weightedValue (B.toPalette.rootExtension q)
        (Sum.elim (fun _ : D => 1 / (Fintype.card (JoinVertex D R) : ℝ))
          (fun i => (Fintype.card (R i) : ℝ) / Fintype.card (JoinVertex D R))) := by
    rw [Palette.weightedValue_clone, pushWeight_joinCollapse_uniform]
  have hr : (canonicalJoin B R).uniformValue = Palette.weightedValue P.rainbowPart μ := by
    rw [uniformValue, canonicalJoin_toPalette]
  constructor
  · have h := Palette.weightedValue_rainbowPart_ge_choose P Set.univ hμ
      (by positivity : 0 ≤ 1 / (Fintype.card (JoinVertex D R) : ℝ))
      (fun _ _ => le_rfl) (fun _ _ _ _ _ _ => Set.mem_univ _)
    simpa only [hv, ← hr, mul_one_div] using h
  · rw [hr, ← hv]
    exact Palette.weightedValue_mono (fun _ ht => (Palette.mem_rainbowPart.mp ht).1) hμ.1

theorem uniformValue_canonicalJoin_objective_bounds [Nonempty D]
    (B : KGraph k D) (hq : 0 < q) (M : ℕ) (hM : ∀ i, Fintype.card (R i) = M) :
    let N : ℝ := Fintype.card (JoinVertex D R)
    let s : ℝ := (q : ℝ) * M / N
    phiObjective q k B.uniformValue s - (k.choose 2 : ℝ) / N ≤ (canonicalJoin B R).uniformValue ∧
      (canonicalJoin B R).uniformValue ≤ phiObjective q k B.uniformValue s := by
  dsimp only
  have hD : (Fintype.card D : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hN : Fintype.card (JoinVertex D R) = Fintype.card D + q * M := by
    simp [JoinVertex, Fintype.card_sigma, hM]
  have hNR : (Fintype.card (JoinVertex D R) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hmass : Palette.IsProbabilityWeight (fun _ : D => 1 / (Fintype.card D : ℝ)) := by
    exact ⟨fun _ => by positivity, by simp [hD]⟩
  have hw : Sum.elim (fun _ : D => 1 / (Fintype.card (JoinVertex D R) : ℝ))
      (fun i => (Fintype.card (R i) : ℝ) / Fintype.card (JoinVertex D R)) =
      Palette.rootWeight q ((q : ℝ) * M / Fintype.card (JoinVertex D R))
        (fun _ : D => 1 / (Fintype.card D : ℝ)) := by
    funext x
    cases x with
    | inl d =>
      simp only [Sum.elim_inl, Palette.rootWeight]
      have hNR' : (Fintype.card (JoinVertex D R) : ℝ) =
          Fintype.card D + (q : ℝ) * M := by exact_mod_cast hN
      field_simp
      nlinarith only [hNR']
    | inr i =>
      simp only [Sum.elim_inr, Palette.rootWeight, hM]
      field_simp
  have hv := Palette.weightedValue_rootExtension_rootWeight B.toPalette q
    ((q : ℝ) * M / Fintype.card (JoinVertex D R)) hmass
  rw [← hw] at hv
  simpa only [hv, uniformValue] using uniformValue_canonicalJoin_bounds (R := R) B

end SingletonTransfer.KGraph
