module

public import SingletonTransfer.Palette.ShadowSelectorParameters
public import SingletonTransfer.Palette.ShadowCoordinateBudget
public import SingletonTransfer.Palette.ShadowSelectorStars
public import SingletonTransfer.Palette.RootSectionLabels
public import SingletonTransfer.Palette.StarCliqueDeficiency
public import SingletonTransfer.Weighted.HeavySectionAssignment
public import SingletonTransfer.Weighted.SetSliceAssignments

/-!
# The actual weighted dense-shadow product selector

Positive arbitrary factor weights suffice. Every kernel, exact-marginal
clique distribution, heavy section, shadow slice, root label, and forbidden
homomorphism used below is constructed from the actual palettes. The
numerical hypotheses are isolated in a scalar parameter record.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w z y
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} [Fintype W] [DecidableEq W]
  {α : Type z} [Nonempty α] {C : α → Type y} [∀ a, Fintype (C a)]
  {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W} {A : ∀ a, Palette 3 (C a)}

attribute [local instance] Classical.propDecidable

theorem exists_valid_factor_of_product_hom_of_shadow_parameters {q h : ℕ}
    (par : ShadowSelectorParameters q h) (hP : ∀ i, (P i).Rainbow)
    (hA : ∀ a, (A a).Rainbow) (hsize : ∀ a, Fintype.card (C a) ≤ h)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hpos : ∀ i x, 0 < μ i x)
    (hdeg : ∀ i, (P i).AverageCoordinateDegreeAbove (μ i) (shadowSelectorThreshold q))
    (φ : Hom (pi P) T) (hT : RootClass A q T) :
    ∃ j, ∃ ρ : X j → Option (Fin q), ValidRootLabelling A (P j) ρ := by
  classical
  obtain ⟨R, hRq, hR, hdef⟩ := hT
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by have := par.q_large; omega)
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
  have hr : 0 < shadowSelectorNorm q := by unfold shadowSelectorNorm; positivity
  have hb : 0 ≤ shadowSelectorMissing q := by unfold shadowSelectorMissing; positivity
  have hdelta : 0 ≤ par.eta / q := div_nonneg par.eta_pos.le hq0.le
  have hsimple (i : ι) (x : X i) :
      1 - 3 / (q : ℝ) ≤ averageCoordinateDegree (P i) (μ i) x := by
    have hd := hdeg i x (hpos i x)
    have he : 0 ≤ 3 / (q : ℝ) ^ 2 := by positivity
    dsimp only [shadowSelectorThreshold] at hd
    linarith only [hd, he]
  have hexK (i : ι) := exists_compatibilityKernel_of_average (P i) (hμ i) (hpos i)
    (by positivity : 0 < 3 / (q : ℝ)) par.kernel_small (hsimple i)
  choose K hKpos hsupport hK hmean0 hsym using hexK
  have hmean (i : ι) : MeanZeroBound (μ i) (K i) (shadowSelectorNorm q) := by
    intro f hf
    apply (hmean0 i f hf).trans
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg (hμ i).1 f)
    apply (sq_le_sq₀ (by positivity) hr.le).mpr
    unfold shadowSelectorNorm
    have hqinv : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hq0.le
    simp only [div_eq_mul_inv]
    nlinarith only [hqinv]
  have hshadow (i : ι) (x : X i) :
      mass (μ i) ((P i).shadowNonneighbors x) ≤ shadowSelectorMissing q :=
    (shadowNonneighbors_mass_lt (hμ i) par.shadow_small par.shadow_square
      (hdeg i) (hpos i x)).le
  have hexν (i : ι) := exists_exact_clique_marginals (P i) (hP i) (by decide : 2 ≤ 3)
    par.length_three (hμ i)
    (fun x _ => hsimple i x)
    (by simpa only [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] using par.clique_small)
  choose ν hν hcomplete hmarg using hexν
  have hmarg' (i : ι) (a : Fin par.length) (x : X i) :
      (∑ t, if t a = x then ν i t else 0) = μ i x := by
    convert hmarg i a x using 1
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> rfl
  have hn : 0 < par.length := by have := par.length_three; omega
  have hdata : mass (piWeight μ) (Finset.univ.filter fun x => φ x ∉ R) ≤ par.eta := by
    let a : α := Classical.arbitrary α
    have hm := data_mass_mul_le_of_complete_marginals P hν
      (fun i t ht => (hcomplete i t ht).2) hmarg' φ (hA a) R (hdef a) (hsize a)
    apply le_trans _ par.data_small
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < par.length)).mpr
    simpa only [mul_comm] using hm
  obtain ⟨assign, hnone, hlarge, hanchor⟩ := exists_heavy_section_assignment
    hμ hK hKpos hmean hr (fun z : R => productRootFiber φ z.val)
    (fun z => productRootFiber_independent hsupport φ hR z.property)
    par.heavy_cut par.anchor_size
  let S : R → ∀ i, Finset (X i) := fun z i => rootSectionSet μ φ z.val i (shadowSelectorNorm q)
  let leak := shadowSelectorNorm q ^ 2 / par.anchor +
    shadowSelectorMissing q * shadowSelectorNorm q
  have hleak0 : 0 ≤ leak := add_nonneg (div_nonneg (sq_nonneg _) par.anchor_pos.le)
    (mul_nonneg hb hr.le)
  have hslices := coordinateSliceUnion_mass_ge_of_set_assignment hμ φ R assign S
    hdelta hleak0 hRq (fun z hz => by
      convert hnone z hz using 1
      congr 1
      ext x
      simp only [productRootFiber, Finset.mem_filter]) (fun z i a hz => by
      convert productRootFiber_leak_le hμ hK hKpos hmean hsupport φ hR z.property
        i par.anchor_pos hr.le (hanchor z i a hz) (hshadow i a) using 1
      congr 1
      ext x
      simp only [productRootFiber, Finset.mem_filter, S])
  have hcoverage : 1 - 3 * par.eta ≤
      mass (piWeight μ) (coordinateSliceUnion (assignedSets assign S)) := by
    have hc : (q : ℝ) * (par.eta / q) = par.eta := by field_simp
    have hl := par.leak_small
    change (q : ℝ) * leak ≤ par.eta at hl
    nlinarith only [hslices, hdata, hc, hl]
  have hcounts : (∑ i, ((assignedRoots assign i).card : ℝ)) ≤ (q : ℝ) := by
    exact_mod_cast (sum_card_assignedRoots_le assign).trans (by simpa only [Fintype.card_coe] using hRq)
  obtain ⟨j, hj⟩ := exists_coordinate_of_independent_shadow_covers P hμ
    (Nat.cast_le.mpr par.q_large)
    (fun i => (hdeg i).lt_weightedValue (hμ i)) hshadow
    (assignedRoots assign) (fun i z => S z i)
    (fun i z _ => rootSectionSet_independent hμ hK hKpos hmean hsupport φ hR z.property hr.le i)
    hcounts hcoverage par.coverage_small
  let e : R ↪ Fin q := rootLabel R hRq
  let ρ : X j → Option (Fin q) := rootSectionLabels μ φ R e j (shadowSelectorNorm q)
  have hnorepeat : NoRepeatedRootLabels (P j) ρ :=
    noRepeated_rootSectionLabels hμ hK hKpos hmean hsupport φ R hR e hr.le j
  have hstarbound (x : X j) (hx : x ∈ rootDataColors ρ) :
      mass (piWeight (fun i : {i // i ≠ j} => μ i)) (rootLineEvent φ R j x) ≤
        shadowSelectorStarBound q par.eta := by
    have hstar : ∀ z : R, productRootSectionMass μ φ z.val j x ≤ shadowSelectorNorm q :=
      (rootSectionLabels_eq_none_iff μ φ R e j (shadowSelectorNorm q) x).mp
        ((mem_rootDataColors ρ x).mp hx)
    have hbound := rootLineEvent_mass_le_of_primary_sections hμ hK hKpos hmean hsupport
      φ R hR j (assignedRoots assign j) (Nat.cast_le.mpr hRq) hr.le par.anchor_pos
      (div_pos par.eta_pos (by norm_num : (0 : ℝ) < 6))
      (div_pos par.eta_pos (by positivity : (0 : ℝ) < 2 * q)) par.high_cut (hshadow j)
      (fun z hz => by
        obtain ⟨a, ha⟩ := (mem_assignedRoots assign j z).mp hz
        exact hlarge z j a ha)
      (fun z hz => by
        obtain ⟨a, ha⟩ := (mem_assignedRoots assign j z).mp hz
        exact ⟨a, hanchor z j a ha⟩) x hstar
    have hrest : (R.card : ℝ) - (assignedRoots assign j).card ≤ 12 * par.eta * q := by
      have hcard : (R.card : ℝ) ≤ q := Nat.cast_le.mpr hRq
      nlinarith only [hj, hcard]
    have hm := mul_le_mul_of_nonneg_right hrest hr.le
    dsimp only [shadowSelectorStarBound]
    linarith only [hbound, hm]
  have hstarpos : 0 ≤ shadowSelectorStarBound q par.eta := by
    have hη := par.eta_pos
    unfold shadowSelectorStarBound shadowSelectorMissing shadowSelectorNorm
    positivity
  refine ⟨j, ρ, hnorepeat, ?_⟩
  exact deficient_induce_of_small_root_lines φ j R hdef hA hsize par.length_large
    (fun i : {i // i ≠ j} => hν i) (fun i t ht => (hcomplete i t ht).2)
    (fun i a x => hmarg' i a x) (rootDataColors ρ) hstarpos par.star_small hstarbound

end SingletonTransfer.Palette
