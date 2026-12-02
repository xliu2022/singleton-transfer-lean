module

public import SingletonTransfer.Palette.UniformRootRepairCore
public import SingletonTransfer.Transforms.EffectiveTernaryRepairStability

/-!
# An executable tolerance for actual stable root cores

This positive rational tolerance is calculated before the host palette,
its real weights and the original deficient capacity. The resulting core
retains all original geometric and root-label conclusions.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {ι : Type v} {W : ι → Type w}

def effectiveRootRepairCoreTolerance (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) : ℚ :=
  (effectiveTernaryRepairTolerance q hq hκ hζ he / 26)^2

theorem effectiveRootRepairCoreTolerance_pos (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) :
    0 < effectiveRootRepairCoreTolerance q hq hκ hζ he :=
  sq_pos_of_pos (div_pos (effectiveTernaryRepairTolerance_pos q hq hκ hζ he) (by norm_num))

attribute [local instance] Classical.propDecidable

theorem effectiveRootRepairCoreTolerance_spec (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e : ℚ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e) :
    ∀ (V : Type u) [Fintype V],
      ∀ (A : ∀ i, Palette 3 (W i)) (a : ℝ),
      a ∈ Set.Icc (0 : ℝ) (1-(κ : ℝ)) → deficientCoordinateCapacity A ≤ a →
      ∀ (Q Q₀ : Palette 3 V) (μ : V → ℝ), IsProbabilityWeight μ →
      Q.CoordinateDegreeAtLeast μ (phi q 3 a) → Q₀.tuples ⊆ Q.tuples →
      ∀ ρ : V → Option (Fin q), ValidRootLabelling A Q₀ ρ →
        mass (piWeight (fun _ : Fin 3 => μ)) (Q.tuples \ Q₀.tuples) ≤
          (effectiveRootRepairCoreTolerance q hq hκ hζ he : ℝ) →
        Nonempty (RootRepairCore A q Q μ a (κ : ℝ) (ζ : ℝ) (e : ℝ)) := by
  let δ : ℝ := effectiveTernaryRepairTolerance q hq hκ hζ he
  have hδ : 0 < δ := Rat.cast_pos.mpr (effectiveTernaryRepairTolerance_pos q hq hκ hζ he)
  have hδhalf : δ ≤ 1/2 := by
    dsimp only [δ]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (effectiveTernaryRepairTolerance_le_half q hq hκ hζ he)
  have hκR : (0 : ℝ) < κ := Rat.cast_pos.mpr hκ
  let τ : ℝ := δ / 26
  let θ : ℝ := τ ^ 2
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hratio : θ / τ = τ := by dsimp only [θ]; field_simp
  have hsmall : 3 * θ / τ < 1 := by
    rw [mul_div_assoc, hratio]
    dsimp only [τ]
    linarith only [hδhalf]
  intro V _ A a ha hcap Q Q₀ μ hμ hdeg hsub ρ hvalid hcost
  have hθeq : (effectiveRootRepairCoreTolerance q hq hκ hζ he : ℝ) = θ := by
    simp only [effectiveRootRepairCoreTolerance, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
    rfl
  rw [hθeq] at hcost
  obtain ⟨C, hCpos, hCbad, hCdeg⟩ := exists_normalized_coordinate_core Q Q₀ hsub hμ
    hdeg hτ hcost hsmall
  let ν := normalizedRestriction μ C
  let R := Q₀.induce C
  let ℓ : C → Option (Fin q) := fun x => ρ x.val
  let ε : ℝ := 13 * τ
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hprob : IsProbabilityWeight ν := isProbabilityWeight_normalizedRestriction hμ.1 C hCpos
  have hlabel : ValidRootLabelling A R ℓ := hvalid.induce C
  have hdegree : R.CoordinateDegreeAtLeast ν (phi q 3 a - ε) := by
    have heq : phi q 3 a - τ - 12 * θ / τ = phi q 3 a - ε := by
      rw [mul_div_assoc, hratio]
      dsimp only [ε]
      ring
    simpa only [heq] using hCdeg
  have hZ : mass μ Cᶜ ∈ Set.Icc (0 : ℝ) δ := by
    refine ⟨mass_nonneg hμ.1 _, ?_⟩
    rw [mul_div_assoc, hratio] at hCbad
    have ht : 3 * τ ≤ δ := by dsimp only [τ]; linarith only [hδ]
    exact hCbad.trans ht
  have hE : ε ∈ Set.Icc (0 : ℝ) δ := by
    refine ⟨hε, ?_⟩
    dsimp only [ε, τ]
    linarith only [hδ]
  have hmass := hlabel.mass_bounds hq hprob hdegree hcap
  have ha1 : a ≤ 1 := by linarith only [ha.2, hκR]
  obtain ⟨s, hs, hcross, _, _, _⟩ := exists_ternary_degree_crossing q hq ha1
  have hnumeric := effectiveTernaryRepairTolerance_spec q hq hκ hζ he ha hs hcross (rootBlockMass ν ℓ)
    (rootBlockMass_nonneg hprob.1 ℓ) (sum_rootBlockMass_mem_Icc hprob ℓ).2
    hZ hE hmass.1 hmass.2
  refine ⟨{
    colors := C
    retained_pos := hCpos
    relation := R
    relation_subset := ?_
    labels := ℓ
    valid := hlabel
    loss := ε
    loss_nonneg := hε
    degree := hdegree
    numeric := hnumeric }⟩
  intro t ht
  exact mem_induce.mpr (hsub (mem_induce.mp ht))


end SingletonTransfer.Palette
