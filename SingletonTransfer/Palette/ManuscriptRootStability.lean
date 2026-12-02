module

public import SingletonTransfer.Palette.ManuscriptStableBlocks
public import SingletonTransfer.Transforms.ManuscriptStabilityEstimates

/-! Manuscript Lemma 5.7 at its displayed epsilon, yielding literal
original root/data sets and a deficient subrelation on the data set. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open scoped BigOperators
open WeightedKernel
universe u v w
variable {ι : Type u} {W : ι → Type v} {V : Type w} [Fintype V]
attribute [local instance] Classical.propDecidable

theorem exists_manuscript_stable_blocks
    (A : ∀ i, Palette 3 (W i)) (q : ℕ) (hq : 100 ≤ q)
    {a κ ρ s : ℝ} (ha0 : 0 ≤ a) (hκ : 0 < κ) (ha : a ≤ 1-κ)
    (hcap : deficientCoordinateCapacity A ≤ a) (hlarge : 20000 ≤ (q : ℝ)*κ)
    (hρ : 0 < ρ) (hρq : ρ ≤ 1/(100*(q : ℝ)))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hcross : ternaryDegreeGap q a s=0)
    (Q Q₀ : Palette 3 V) (μ : V → ℝ)
    (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (hdegree : Q.CoordinateDegreeAtLeast μ (phi q 3 a))
    (hsub : Q₀.tuples ⊆ Q.tuples) (labels : V → Option (Fin q))
    (hlabels : ValidRootLabelling A Q₀ labels)
    (hcost : mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤
      manuscriptStabilityEpsilon q ρ) :
    Nonempty (ManuscriptStableBlocks A q Q μ a ρ s) := by
  have hq0 : 0 < q := by omega
  have hq5 : 5 ≤ q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have ha1 : a ≤ 1 := by linarith only [ha,hκ]
  obtain ⟨hρ1,hZ,_,hZρ⟩ := manuscript_stability_small_parameters q hq hρ hρq
  let τ : ℝ := manuscriptStabilityZ q ρ/16
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hratio : manuscriptStabilityEpsilon q ρ/τ=τ := by
    change τ^2/τ=τ
    field_simp
  have hsmall : 3*manuscriptStabilityEpsilon q ρ/τ < 1 := by
    rw [mul_div_assoc,hratio]
    dsimp only [τ]
    linarith only [hZρ,hρ1]
  obtain ⟨C,hC,hCbad,hCdegree⟩ := exists_normalized_coordinate_core Q Q₀ hsub hμ
    hdegree hτ hcost hsmall
  let ν := normalizedRestriction μ C
  let R := Q₀.induce C
  let ℓ : C → Option (Fin q) := fun x => labels x.val
  have hν : IsProbabilityWeight ν := isProbabilityWeight_normalizedRestriction hμ.1 C hC
  have hvalid : ValidRootLabelling A R ℓ := hlabels.induce C
  have hdeg : R.CoordinateDegreeAtLeast ν (phi q 3 a-manuscriptStabilityZ q ρ) := by
    rw [mul_div_assoc,hratio] at hCdegree
    apply hCdegree.mono
    dsimp only [τ]
    linarith only [hZ]
  have hbounds := hvalid.mass_bounds hq5 hν hdeg hcap
  have hrange := manuscript_ternary_crossing_range q hq ha0 ha hκ hlarge hs hcross
  have hbad : mass μ Cᶜ ≤ 3*manuscriptStabilityZ q ρ/16 := by
    rw [mul_div_assoc,hratio] at hCbad
    simpa only [τ,mul_div_assoc] using hCbad
  obtain ⟨_,_,hrootlower,hdatalower,hclose,hdataNum,hrootNum,hcrossNum⟩ :=
    manuscript_stability_mass_estimates q hq ⟨ha0,ha1⟩ hs hcross hrange.1 hrange.2.2.2.1
      hρ hρq (mass_nonneg hμ.1 Cᶜ) hbad (rootBlockMass ν ℓ)
      (rootBlockMass_nonneg hν.1 ℓ) (sum_rootBlockMass_mem_Icc hν ℓ).2 hbounds.1 hbounds.2
  have hretained : mass μ C=1-mass μ Cᶜ := by
    rw [mass_compl_eq_one_sub hμ]
    ring
  apply manuscriptStableBlocks_of_core A hq0 Q μ hμ hpos C hC R ?_ ℓ hvalid hdeg
    (fun i => (by positivity : 0 < 98/(100*(q : ℝ))).trans_le (hrootlower i))
    (by simpa only [hretained] using hclose)
    (by simpa only [hretained] using hdatalower) hdataNum hrootNum hcrossNum
  intro t ht
  exact mem_induce.mpr (hsub (mem_induce.mp ht))

/-- The hypothesis is an actual map into the root class; the internal
valid labelling is obtained from that map. -/
theorem exists_manuscript_stable_blocks_of_rootClass_hom
    (A : ∀ i, Palette 3 (W i)) (q : ℕ) (hq : 100 ≤ q)
    {a κ ρ s : ℝ} (ha0 : 0 ≤ a) (hκ : 0 < κ) (ha : a ≤ 1-κ)
    (hcap : deficientCoordinateCapacity A ≤ a) (hlarge : 20000 ≤ (q : ℝ)*κ)
    (hρ : 0 < ρ) (hρq : ρ ≤ 1/(100*(q : ℝ)))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hcross : ternaryDegreeGap q a s=0)
    (Q Q₀ : Palette 3 V) (μ : V → ℝ)
    (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (hdegree : Q.CoordinateDegreeAtLeast μ (phi q 3 a))
    (hsub : Q₀.tuples ⊆ Q.tuples)
    (hmap : ∃ T : FinitePalette 3, RootClass A q T.palette ∧ Nonempty (Hom Q₀ T.palette))
    (hcost : mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤
      manuscriptStabilityEpsilon q ρ) :
    Nonempty (ManuscriptStableBlocks A q Q μ a ρ s) := by
  obtain ⟨labels,hlabels⟩ := (exists_rootClass_hom_iff_rootLabelling A Q₀).mp hmap
  exact exists_manuscript_stable_blocks A q hq ha0 hκ ha hcap hlarge hρ hρq hs hcross
    Q Q₀ μ hμ hpos hdegree hsub labels hlabels hcost

end SingletonTransfer.Palette
