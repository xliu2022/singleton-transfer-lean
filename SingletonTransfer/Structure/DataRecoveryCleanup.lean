module

public import SingletonTransfer.Structure.HomCountCleanup
public import SingletonTransfer.Structure.AnchorLoss

/-!
# Hom-free cleanup of the actual recovered data regions

The local tests use ambient-normalized counts. A positive limiting data
proportion converts these to ordinary homomorphism densities on the actual
induced vertex subtype. Finite removal then produces genuine hom-free cores
with negligible deletion at both the data and ambient scales.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter Palette
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v w
variable {k q : ℕ} {U : Type u} [Fintype U] [DecidableEq U]
  {N : ℕ → ℕ}

theorem tendsto_card_atTop_of_positive_fraction
    (D : ℕ → ℕ) (hN : Tendsto N atTop atTop) {b : ℝ} (hb : 0 < b)
    (hfrac : Tendsto (fun j => (D j : ℝ) / N j) atTop (nhds b)) :
    Tendsto D atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have hmul := hfrac.pos_mul_atTop hb (tendsto_natCast_atTop_atTop.comp hN)
  apply hmul.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

theorem homCountDensity_induced_data (Q : KGraph k U)
    {n : ℕ} (G : KGraph k (Fin n)) (label : Fin n → Option (Fin q)) :
    homCountDensity Q (G.induce (labelFiber label none)) = dataHomDensity Q G label := by
  simp only [homCountDensity, dataHomDensity, Fintype.card_coe]
  congr 4

theorem tendsto_induced_homCountDensity_of_dataHomMass (Q : KGraph k U)
    (G : (j : ℕ) → KGraph k (Fin (N j)))
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (hN : Tendsto N atTop atTop) {b : ℝ} (hb : 0 < b)
    (hfrac : Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j)
      atTop (nhds b))
    (hcount : Tendsto (fun j => dataHomMass Q (G j) (label j)) atTop (nhds 0)) :
    Tendsto (fun j => homCountDensity Q ((G j).induce (labelFiber (label j) none)))
      atTop (nhds 0) := by
  have hD := tendsto_card_atTop_of_positive_fraction
    (fun j => (labelFiber (label j) none).card) hN hb hfrac
  have hlim := hcount.div (hfrac.pow (Fintype.card U)) (ne_of_gt (pow_pos hb _))
  rw [zero_div] at hlim
  apply hlim.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop 1)] with j hj
  change dataHomMass Q (G j) (label j) /
    (((labelFiber (label j) none).card : ℝ) / N j) ^ Fintype.card U = _
  rw [homCountDensity_induced_data,
    dataHomMass_eq_dataHomDensity Q (G j) (label j) (by exact hj), Fintype.card_fin]
  have hnum : ((labelFiber (label j) none).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hden : (N j : ℝ) ≠ 0 := by
    have hc := Finset.card_le_univ (labelFiber (label j) none)
    rw [Fintype.card_fin] at hc
    exact Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hnum hden))

variable {ι : Type v} {C : ι → Type w}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

omit [∀ i, DecidableEq (C i)] in
/-- Clean the actual data subtype. All input counts and all output deletion
sets refer to real finite hypergraphs, not an abstract recovery certificate. -/
theorem tendsto_dataCore_deletion
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (G : (j : ℕ) → KGraph k (Fin (N j)))
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (hN : Tendsto N atTop atTop) {b : ℝ} (hb : 0 < b)
    (hfrac : Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j)
      atTop (nhds b))
    (hcounts : ∀ i : HomImageIndex F h,
      Tendsto (fun j => dataHomMass (homImageFamily F h i) (G j) (label j))
        atTop (nhds 0)) :
    Tendsto (fun j =>
      ((((G j).induce (labelFiber (label j) none)).edges \
        (homFreeCoreOn F hF ((G j).induce (labelFiber (label j) none))).edges).card : ℝ) /
        ((labelFiber (label j) none).card : ℝ) ^ k) atTop (nhds 0) := by
  let D := fun j => labelFiber (label j) none
  have hD : Tendsto (fun j => Fintype.card (D j)) atTop atTop := by
    simpa only [D, Fintype.card_coe] using
      tendsto_card_atTop_of_positive_fraction (fun j => (labelFiber (label j) none).card)
        hN hb hfrac
  have hc := tendsto_homFreeCoreOn_deletion_of_homCounts F hk hF hsize
    (fun j => D j) (fun j => (G j).induce (D j)) hD
      (fun i => tendsto_induced_homCountDensity_of_dataHomMass
        (homImageFamily F h i) G label hN hb hfrac (hcounts i))
  simpa only [D, Fintype.card_coe] using hc

omit [∀ i, DecidableEq (C i)] in
theorem tendsto_dataCore_ambient_deletion
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (G : (j : ℕ) → KGraph k (Fin (N j)))
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (hN : Tendsto N atTop atTop) {b : ℝ} (hb : 0 < b)
    (hfrac : Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j)
      atTop (nhds b))
    (hcounts : ∀ i : HomImageIndex F h,
      Tendsto (fun j => dataHomMass (homImageFamily F h i) (G j) (label j))
        atTop (nhds 0)) :
    Tendsto (fun j =>
      ((((G j).induce (labelFiber (label j) none)).edges \
        (homFreeCoreOn F hF ((G j).induce (labelFiber (label j) none))).edges).card : ℝ) /
        (N j : ℝ) ^ k) atTop (nhds 0) := by
  have hD := tendsto_card_atTop_of_positive_fraction
    (fun j => (labelFiber (label j) none).card) hN hb hfrac
  have hd := (tendsto_dataCore_deletion F hk hF hsize G label hN hb hfrac hcounts).mul
    (hfrac.pow k)
  rw [zero_mul] at hd
  apply hd.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop 1)] with j hj
  have hne : ((labelFiber (label j) none).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  rw [div_pow]
  field_simp

omit [∀ i, DecidableEq (C i)] in
theorem tendsto_dataCore_deletion_of_recoveryLoss
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (G : (j : ℕ) → KGraph k (Fin (N j))) (w : ℝ)
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (hN : Tendsto N atTop atTop) (hb : 0 < 1 - (q : ℝ) * w)
    (hL : Tendsto (fun j => partitionRecoveryLoss (homImageFamily F h) (G j) w (label j))
      atTop (nhds 0)) :
    Tendsto (fun j =>
      ((((G j).induce (labelFiber (label j) none)).edges \
        (homFreeCoreOn F hF ((G j).induce (labelFiber (label j) none))).edges).card : ℝ) /
        (N j : ℝ) ^ k) atTop (nhds 0) :=
  tendsto_dataCore_ambient_deletion F hk hF hsize G label hN hb
    (tendsto_dataFraction_of_recoveryLoss (homImageFamily F h) G w label hN hL)
    (tendsto_dataHomMass_of_recoveryLoss (homImageFamily F h) G w label hL)

end SingletonTransfer.KGraph
