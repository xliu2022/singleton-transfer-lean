module

public import SingletonTransfer.Theorems.SelectorFibers
public import SingletonTransfer.Theorems.SelectorSampling
public import SingletonTransfer.Theorems.SelectorProfiles
public import SingletonTransfer.Theorems.OptimalCoordinateBudget
public import SingletonTransfer.Weighted.HeavyAssignments
public import SingletonTransfer.Weighted.SliceAssignments

/-!
# The weighted product selector

Root fibers are assigned to heavy coordinate sections. Their slice coverage
forces one coordinate to receive almost all assigned roots. Its bad lines
then have small mass, so complete cofactor profiles avoid them and give the
root-class conclusion on every color of the selected source palette.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w x y z a
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {V : ι → Type w} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {U : ι → Type x} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {W : Type y} [Fintype W] [DecidableEq W]
  {α : Type z} [Nonempty α] {C : α → Type a} [∀ b, Fintype (C b)]
  {k h n q : ℕ}

/-- The selector with explicit weighted inputs. `H` may be the induced
positive support of `P`; profiles and the conclusion retain all colors of `P`.
All kernel, sampling, and scalar inputs are supplied from optimal weights and
the manuscript's parameter bound in `ProductSelector`. -/
theorem exists_rootClass_factor_of_weighted_data
    (H : ∀ i, Palette k (X i)) (P : ∀ i, Palette k (V i))
    (E : ∀ i, Palette k (U i)) {T : Palette k W} {A : ∀ b, Palette k (C b)}
    (g : ∀ i, Hom (H i) (P i)) (hg : ∀ i, Function.Injective (g i))
    (f : ∀ i, Hom (P i) (E i)) (φ : Hom (pi E) T)
    (hH : ∀ i, (H i).Rainbow) (hP : ∀ i, (P i).Rainbow)
    (hpair : ∀ i, CoversPairs (E i) (f i))
    (hk : 3 ≤ k) (hkh : k ≤ h)
    (hA : ∀ b, (A b).Rainbow) (hsize : ∀ b, Fintype.card (C b) ≤ h)
    (hqc : 2 * (k.choose 2 : ℝ) ≤ (q : ℝ))
    (hqA : 2 * MomentBounds.correction k ≤ (q : ℝ))
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hopt : ∀ i, weightedValue (H i) (μ i) = lagrangian (H i))
    (hdensity : ∀ i, MomentBounds.threshold k (q : ℝ) < lagrangian (H i))
    {K : ∀ i, X i → X i → ℝ} {ρ η M : ℝ}
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hsupport : ∀ i, Supported
      (fun x y => Compatible (E i) (f i (g i x)) (f i (g i y))) (K i))
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ) (hρpos : 0 < ρ)
    {ν : ∀ i, (Fin n → X i) → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i))
    (hcomplete : ∀ i t, ν i t ≠ 0 → IsCompleteTuple (H i) t)
    (hmarg : ∀ i a x, (∑ t, if t a = x then ν i t else 0) = μ i x)
    (hn : 2 * h ≤ n) (hη : 0 < η) (hM : 0 < M)
    (hdata : ((h : ℝ) - 1) / (n : ℝ) < η)
    (hcut : 24 * ρ ^ 2 ≤ η / (q : ℝ))
    (hsection : ∀ r : ℝ, η / (q : ℝ) < r →
      M ≤ (1 / 4 : ℝ) * (r / ρ) ^ (3 / 2 : ℝ))
    (hleak : (q : ℝ) * (ρ ^ 2 / M) ≤ η)
    (hbudget : 3 * η < (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2))
    (hbad : η * (1 + 12 * (q : ℝ) * ρ) ≤ 1 / 16)
    {R : Finset W} (hR : NoRepeatedRoots T R) (hcard : R.card ≤ q)
    (hdef : Deficient A (T.induce Rᶜ)) : ∃ j, RootClass A q (P j) := by
  classical
  have hqpos : (0 : ℝ) < q :=
    MomentBounds.q_pos_of_pair_bound (by omega) hqc
  have hh : 0 < h := by omega
  have hnpos : 0 < n := by omega
  let ff : ∀ i, V i → U i := fun i => f i
  let gg : ∀ i, X i → V i := fun i => g i
  let F : R → Finset (∀ i, X i) := fun z => selectorFiber ff gg φ z.val
  let D : Finset (∀ i, X i) := Finset.univ.filter fun x => selectorMap ff gg φ x ∉ R
  let δ := η / (q : ℝ)
  let e := ρ ^ 2 / M
  have hδ : 0 ≤ δ := (div_pos hη hqpos).le
  have he : 0 ≤ e := div_nonneg (sq_nonneg _) hM.le
  have hd : mass (piWeight μ) D < η := by
    let b := Classical.choice (inferInstance : Nonempty α)
    have hb := data_mass_le_of_complete_marginals H E hν hcomplete hmarg
      (fun i => (f i).comp (g i)) φ (hA b) R (hdef b) (hsize b) hnpos
    exact hb.trans_lt hdata
  obtain ⟨assign, hnone, hheavy, hoff⟩ := exists_heavy_slice_assignment
    hμ hK hKpos hρ hρpos F
    (fun z => selectorFiber_independent ff gg φ hsupport hR z.property (by omega))
    (fun z i a b hab =>
      selectorSections_crossIndependent ff gg φ hsupport hR z.property i (hg i) (hpair i) hab)
    hcut hM hsection
  let κ := mass (piWeight μ) D + (q : ℝ) * (δ + e)
  have hqδ : (q : ℝ) * δ = η := by
    dsimp [δ]
    field_simp
  have hκ : κ < 3 * η := by
    dsimp [κ, e]
    nlinarith only [hd, hqδ, hleak]
  have hcoverage : 1 - κ ≤ mass (piWeight μ)
      (coordinateSliceUnion (assignedColors assign)) := by
    have hF (z : R) : F z = Finset.univ.filter (fun x => selectorMap ff gg φ x = z.val) := by
      ext x
      simp [F]
    apply coordinateSliceUnion_mass_ge_of_assignment_budget hμ
      (selectorMap ff gg φ) R assign hδ he hcard
    · intro z hz
      simpa only [hF z] using hnone z hz
    · intro z i a hz
      simpa only [hF z] using hoff z i a hz
  have hcount : (∑ i, ((assignedRoots assign i).card : ℝ)) ≤ (q : ℝ) := by
    exact_mod_cast (sum_card_assignedRoots_le assign).trans (by simpa using hcard)
  obtain ⟨j, hj⟩ := exists_coordinate_with_large_optimal_budget_of_slice_coverage
    H hH hk hqc hqA hμ hopt hdensity (assignedColors assign)
    (card_assignedColors_le assign) hcount hcoverage (hκ.trans hbudget)
  let Bz : R → Finset (∀ i : {i // i ≠ j}, X i) :=
    fun z => selectorBadLines ff gg φ j z.val
  let B := Finset.univ.biUnion Bz
  have hsmall (z : R) (hz : z ∈ assignedRoots assign j) :
      mass (piWeight (fun i : {i // i ≠ j} => μ i)) (Bz z) ≤ e := by
    obtain ⟨a, ha⟩ := (mem_assignedRoots assign j z).mp hz
    exact selectorBadLines_mass_le_of_heavy_section ff gg φ hsupport hR z.property
      hμ hK hKpos hρ j (hpair j) a hM (hheavy z j a ha)
  have hother (z : R) (_hz : z ∉ assignedRoots assign j) :
      mass (piWeight (fun i : {i // i ≠ j} => μ i)) (Bz z) ≤ ρ := by
    apply (selectorBadLines_mass_le ff gg φ hsupport hR z.property
      hμ hK hKpos hρ j (hpair j) hρpos.le).trans
    apply (div_le_iff₀ (by linarith : 0 < 1 + ρ)).mpr
    nlinarith only [sq_nonneg ρ]
  have hBbound : mass (piWeight (fun i : {i // i ≠ j} => μ i)) B ≤
      (q : ℝ) * e + 4 * κ * (q : ℝ) * ρ := by
    apply mass_biUnion_le_of_large_part
      (isProbabilityWeight_pi (fun i : {i // i ≠ j} => hμ i)).1
      Bz (assignedRoots assign j) he hρpos.le
      (by exact_mod_cast (show Fintype.card R ≤ q by simpa using hcard)) hj hsmall hother
  have hBsmall : mass (piWeight (fun i : {i // i ≠ j} => μ i)) B < 1 / 2 := by
    have hm := mul_lt_mul_of_pos_right hκ
      (show 0 < 4 * (q : ℝ) * ρ by positivity)
    have herror : (q : ℝ) * e + 4 * κ * (q : ℝ) * ρ <
        η * (1 + 12 * (q : ℝ) * ρ) := by
      dsimp [e]
      nlinarith only [hleak, hm]
    exact (hBbound.trans_lt herror).trans_le (hbad.trans (by norm_num))
  obtain ⟨w, hw, hgood⟩ := exists_complete_profiles_avoiding
    (fun i : {i // i ≠ j} => H i) (fun i => hν i) (fun i => hcomplete i)
    (fun i => hmarg i) hh hn B hBsmall
  refine ⟨j, rootClass_of_clique_profiles f φ j (hP j) (hpair j) hkh hA hsize
    hR hcard hdef (fun l i => g i (w l i)) ?_ ?_⟩
  · intro i a
    exact (g i).map_tuple _ (hw i a)
  · intro l a b hab hroot heq
    change selectorLine ff gg φ j a (w l) ∈ R at hroot
    change selectorLine ff gg φ j a (w l) = selectorLine ff gg φ j b (w l) at heq
    let z : R := ⟨selectorLine ff gg φ j a (w l), hroot⟩
    apply hgood l
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _,
      (mem_selectorBadLines ff gg φ j z.val (w l)).mpr ⟨a, b, hab, rfl, heq.symm⟩⟩

end SingletonTransfer.Palette
