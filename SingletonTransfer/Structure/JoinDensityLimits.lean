module

public import SingletonTransfer.Structure.JoinDensity
public import SingletonTransfer.Structure.DataRecoveryCleanup

/-!
# Recovering the data density from joins with unequal root classes

The root classes may have different finite orders. Their actual proportions
enter a fixed finite polynomial, while the only finite error is the usual
collision probability. This proves the data-density conclusion from the
join-density limit and the limiting class proportions.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter Palette
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {k q : ℕ} {D : Type u} {R : Fin q → Type v}
  [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

theorem uniformValue_canonicalJoin_general_bounds [Nonempty D] (B : KGraph k D) :
    let N : ℝ := Fintype.card (JoinVertex D R)
    let b : ℝ := Fintype.card D / N
    let root : Fin q → ℝ := fun i => Fintype.card (R i) / N
    let model := rootPolynomial q k b root - b ^ k + b ^ k * B.uniformValue
    model - (k.choose 2 : ℝ) / N ≤ (canonicalJoin B R).uniformValue ∧
      (canonicalJoin B R).uniformValue ≤ model := by
  dsimp only
  let ν := Sum.elim (fun _ : D => 1 / (Fintype.card (JoinVertex D R) : ℝ))
    (fun i => (Fintype.card (R i) : ℝ) / Fintype.card (JoinVertex D R))
  have hdata : (∑ d : D, ν (Sum.inl d)) =
      (Fintype.card D : ℝ) / Fintype.card (JoinVertex D R) := by
    simp only [ν, Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  have hscale : ν ∘ Sum.inl = fun _ : D =>
      ((Fintype.card D : ℝ) / Fintype.card (JoinVertex D R)) *
        (1 / (Fintype.card D : ℝ)) := by
    funext d
    dsimp only [ν, Function.comp_apply, Sum.elim_inl]
    have hD : (Fintype.card D : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
    field_simp
  have hv := weightedValue_rootExtension_eq B.toPalette ν
  rw [hdata, hscale, weightedValue_smul] at hv
  have hu : weightedValue B.toPalette (fun _ : D => 1 / (Fintype.card D : ℝ)) =
      B.uniformValue := rfl
  rw [hu] at hv
  simpa only [ν, hv, Function.comp_def, Sum.elim_inr] using
    uniformValue_canonicalJoin_bounds (R := R) B

omit [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem tendsto_rootPolynomial {b w : ℝ} (data : ℕ → ℝ) (root : ℕ → Fin q → ℝ)
    (hb : Tendsto data atTop (nhds b))
    (hw : ∀ i, Tendsto (fun j => root j i) atTop (nhds w)) :
    Tendsto (fun j => rootPolynomial q k (data j) (root j))
      atTop (nhds (rootPolynomial q k b (fun _ => w))) := by
  apply (continuous_weightedValue ((complete k Unit).rootExtension q)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro x
  cases x with
  | inl d => exact hb
  | inr i => exact hw i

section Sequences
variable (Data : ℕ → Type u) (Roots : ℕ → Fin q → Type v)
  [∀ j, Fintype (Data j)] [∀ j, DecidableEq (Data j)]
  [∀ j i, Fintype (Roots j i)] [∀ j i, DecidableEq (Roots j i)]

theorem tendsto_uniformValue_data_of_canonicalJoin
    (B : (j : ℕ) → KGraph k (Data j))
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (Data j) (Roots j))) atTop atTop)
    {b w a β : ℝ} (hb : 0 < b)
    (hdata : Tendsto (fun j => (Fintype.card (Data j) : ℝ) /
      Fintype.card (JoinVertex (Data j) (Roots j))) atTop (nhds b))
    (hroot : ∀ i, Tendsto (fun j => (Fintype.card (Roots j i) : ℝ) /
      Fintype.card (JoinVertex (Data j) (Roots j))) atTop (nhds w))
    (hjoin : Tendsto (fun j => (canonicalJoin (B j) (Roots j)).uniformValue) atTop (nhds β))
    (hβ : β = rootPolynomial q k b (fun _ => w) - b ^ k + b ^ k * a) :
    Tendsto (fun j => (B j).uniformValue) atTop (nhds a) := by
  let N := fun j => Fintype.card (JoinVertex (Data j) (Roots j))
  let d := fun j => (Fintype.card (Data j) : ℝ) / N j
  let root := fun j i => (Fintype.card (Roots j i) : ℝ) / N j
  let P := fun j => rootPolynomial q k (d j) (root j)
  let model := fun j => P j - d j ^ k + d j ^ k * (B j).uniformValue
  have hD := tendsto_card_atTop_of_positive_fraction
    (fun j => Fintype.card (Data j)) hN hb hdata
  have hP : Tendsto P atTop (nhds (rootPolynomial q k b (fun _ => w))) :=
    tendsto_rootPolynomial d root hdata hroot
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (k.choose 2 : ℝ)).comp hN
  have hbds : ∀ᶠ j in atTop,
      (canonicalJoin (B j) (Roots j)).uniformValue ≤ model j ∧
        model j ≤ (canonicalJoin (B j) (Roots j)).uniformValue + (k.choose 2 : ℝ) / N j := by
    filter_upwards [hD.eventually (eventually_ge_atTop 1)] with j hj
    let : Nonempty (Data j) := Fintype.card_pos_iff.mp (by omega)
    have h := uniformValue_canonicalJoin_general_bounds (R := Roots j) (B j)
    dsimp only at h
    exact ⟨h.2, by dsimp only [model, P, d, root, N]; linarith only [h.1]⟩
  have hm : Tendsto model atTop (nhds β) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hjoin
      (by simpa only [add_zero, Function.comp_apply, N] using hjoin.add herr)
      (hbds.mono (fun _ h => h.1)) (hbds.mono (fun _ h => h.2))
  have hlim := ((hm.sub hP).add (hdata.pow k)).div (hdata.pow k) (ne_of_gt (pow_pos hb k))
  have hvalue : (β - rootPolynomial q k b (fun _ => w) + b ^ k) / b ^ k = a := by
    rw [hβ]
    field_simp
    ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop 1)] with j hj hNj
  have hdp : d j ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by exact ne_of_gt hNj))
  change (model j - P j + d j ^ k) / d j ^ k = (B j).uniformValue
  dsimp only [model]
  field_simp
  ring

end Sequences
end SingletonTransfer.KGraph
